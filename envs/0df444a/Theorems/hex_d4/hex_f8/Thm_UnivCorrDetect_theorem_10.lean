-- Prove2me | Theorems.hex_d4.hex_f8.Thm_UnivCorrDetect_theorem_10
-- name    : UnivCorrDetect.theorem_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:12.478392+00:00
-- url     : https://prove2.me/theorems/d4f85b2a-aa0c-5ccf-9313-65a3641eb7a2
-- title:
--   Theorem 10 — universal cq channel coding with unknown shared-randomness assistance
-- statement:
--   Let $\mathcal X$ be a finite alphabet, $B$ a finite-dimensional system, and $R$ a real rate. There is a single sequence of shared-randomness-assisted codes for $n$ uses with $M_n=\lceil2^{nR}\rceil$ messages: $k_n$ shared symbols, an encoder $f_n:[M_n]\times\mathcal X^{k_n}\to\mathcal X^n$, and POVMs $\{\Lambda^s_m\}_m$. The sequence depends on neither the channel nor the distribution of the shared randomness. Fix any cq channel $W:\mathcal X\to\mathcal D(\mathcal H_B)$, $x\mapsto\rho^x$, and any distribution $p$ on $\mathcal X$ with $R<I(X:B)_\rho$, $\rho_{XB}=\sum_xp(x)|x\rangle\langle x|\otimes\rho^x_B$. When the shared symbols are i.i.d. $\sim p$, for every $\varepsilon>0$ and all large $n$,
--   $$1-\mathbb E_{S\sim p^{\otimes k_n}}\operatorname{Tr}[\Lambda^S_m\rho^{f_n(m,S)}]\le\varepsilon\quad\text{for every }m\in[M_n].$$
--
--   Differences from the source:
--   - generalization: R > 0 (Definition 9) → any real R; reason: for R ≤ 0, M_n = 1 and the code with Λ = I has error 0; for R > 0 it is the printed theorem
--   - reading: rate R with 2^(n·rate) messages → ⌈2^(n·rate)⌉ messages (msgCount); reason: rates are real; the ceiling gives at least 2^(n·rate) messages and agrees whenever 2^(n·rate) is an integer
--   - reading: shared randomness sampled from p, code fixed independently of W and p → S = k_n i.i.d. samples of p; (k_n, f_n, Λ_n) chosen before W and p; reason: the theorem lists W and p among what the parties need not know; the proof shares nM_n copies of p
--   - encoding: I(A:B)_ρ := D(ρ_AB‖ρ_A⊗ρ_B) (Eq. (5)) → S(A)+S(B)−S(AB) in bits (published DattaDiscord.mutualInfo); reason: the paper's own identity (5); equal for every state
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Theorem 10, p. 10

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic
import Definitions.hex_0b.hex_93.Def_UnivCorrDetect_SRCode
import Definitions.hex_8e.hex_0c.Def_DattaDiscord_mutualInfo

namespace UnivCorrDetect

/-- arXiv:2609.29954v1, Theorem 10, p. 10. Universal cq channel coding with unknown
shared-randomness assistance: for finite `X`, `B` and a rate `R` there is one sequence of
shared-randomness-assisted codes with `⌈2^{nR}⌉` messages, chosen without knowledge of the channel
or of the distribution `p` from which the shared i.i.d. symbols are drawn, such that for every cq
channel `W : X → D(H_B)` and every distribution `p` on `X` with `R < I(X:B)_ρ`,
`ρ_{XB} = Σ_x p(x)|x⟩⟨x| ⊗ ρ^x_B`, the maximal error `max_m (1 − E_S Tr[Λ^S_m ρ^{f(m,S)}])` tends
to `0`. -/
theorem theorem_10 (X B : Type) [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (R : ℝ) :
    ∃ code : (n : ℕ) → SRCode X B n (msgCount R n),
      ∀ (W : X → Matrix B B ℂ) (p : X → ℝ), (∀ x, QAlgorithms.IsDensityMatrix (W x)) →
        IsProbVec p → R < DattaDiscord.mutualInfo (cqState p W) →
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m, (code n).error p W m ≤ ε := by sorry

end UnivCorrDetect
