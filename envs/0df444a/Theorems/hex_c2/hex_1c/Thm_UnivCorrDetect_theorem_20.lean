-- Prove2me | Theorems.hex_c2.hex_1c.Thm_UnivCorrDetect_theorem_20
-- name    : UnivCorrDetect.theorem_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:46.79114+00:00
-- url     : https://prove2.me/theorems/c21cb094-dfba-5c6c-86c1-a7de283cc08a
-- title:
--   Theorem 20 — universal entanglement-assisted quantum Gel'fand–Pinsker channel coding
-- statement:
--   Let $A$, $S$, $S'$, $C$, $B$ be finite-dimensional systems, $|\tau\rangle_{SS'}$ a pure state, and $\theta_{ASC}$ a state with $\theta_S=\tau_S$. Let $R_1,R_2$ be reals. There is a single sequence of entanglement-assisted Gel'fand–Pinsker codes for $(N^{\otimes n},\tau^{\otimes n})$ with $M_n=\lceil2^{n(R_1-R_2)}\rceil$ messages, depending on $\tau$, $\theta_{ASC}$, $R_1$, $R_2$ but not on the channel. For every quantum channel $N:\mathcal D(\mathcal H_A\otimes\mathcal H_S)\to\mathcal D(\mathcal H_B)$ with
--   $$R_1<I(B:C)_{(N\otimes\mathrm{id}_C)(\theta_{ASC})}\quad\text{and}\quad R_2>I(S:C)_\theta,$$
--   and every $\varepsilon>0$, for all large $n$, $1-\operatorname{Tr}[\Lambda^m(N^{\otimes n}\circ\mathcal E^m)(\theta^{(n)}_{EC}\otimes\tau^{\otimes n})]\le\varepsilon$ for every message $m$.
--
--   Differences from the source:
--   - generalization: achievable rate R1 − R2 > 0 (Definition 19) → any reals R1, R2; reason: for R1 − R2 ≤ 0, M_n = 1 and the decoder Λ = I has error 0
--   - reading: rate R1 − R2 with 2^(n·rate) messages → ⌈2^(n·rate)⌉ messages (msgCount); reason: rates are real; the ceiling gives at least 2^(n·rate) messages and agrees whenever 2^(n·rate) is an integer
--   - reading: codes that can depend on θ_ASC; shared state θ_EC in the need-to-know list → one code sequence chosen from τ, θ_ASC, R1, R2 before N; its shared state θ_EC is part of the code; reason: Definition 19 includes the shared state in the code (printed once as θ^{EB'}); the proof uses copies of a purification of θ_C
--   - encoding: pure state |τ⟩_{SS'} → unit vector τ : S × S' → ℂ with τ_{SS'} = |τ⟩⟨τ|; reason: same objects
--   - encoding: CPTP maps → Kraus families (published WildeQIT.QChannel); reason: Choi–Kraus theorem: the same class of maps in finite dimension
--   - encoding: I(A:B)_ρ := D(ρ_AB‖ρ_A⊗ρ_B) (Eq. (5)) → S(A)+S(B)−S(AB) in bits (published DattaDiscord.mutualInfo); reason: the paper's own identity (5); equal for every state
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Theorem 20, p. 19

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic
import Definitions.hex_69.hex_8b.Def_UnivCorrDetect_Correlations
import Definitions.hex_ee.hex_bc.Def_UnivCorrDetect_GPCode
import Definitions.hex_8e.hex_0c.Def_DattaDiscord_mutualInfo

namespace UnivCorrDetect

/-- arXiv:2609.29954v1, Theorem 20, p. 19. Universal entanglement-assisted quantum Gel'fand–Pinsker
channel coding: fix finite `A`, `S`, `S'`, `C`, `B`, a pure state `|τ⟩_{SS'}` and a state
`θ_{ASC}` with `θ_S = τ_S`, and rates `R₁`, `R₂`. There is one sequence of entanglement-assisted
Gel'fand–Pinsker codes with `⌈2^{n(R₁−R₂)}⌉` messages, depending on `τ`, `θ_{ASC}`, `R₁`, `R₂`
but not on the channel, whose maximal error over messages tends to `0` for every quantum channel
`N : D(H_A ⊗ H_S) → D(H_B)` with `R₁ < I(B:C)_{(N ⊗ id_C)(θ_{ASC})}` and `R₂ > I(S:C)_θ`. -/
theorem theorem_20 (A S S' C B : Type) [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [Fintype S'] [DecidableEq S'] [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
    (τ : S × S' → ℂ) (hτ : ∑ i, ‖τ i‖ ^ 2 = 1)
    (θ : Matrix ((A × S) × C) ((A × S) × C) ℂ) (hθ : QAlgorithms.IsDensityMatrix θ)
    (hθS : QAlgorithms.traceLeft (QAlgorithms.traceRight θ) =
      QAlgorithms.traceRight (pureState τ))
    (R₁ R₂ : ℝ) :
    ∃ code : (n : ℕ) → GPCode A S' B n (msgCount (R₁ - R₂) n),
      ∀ N : WildeQIT.QChannel (A × S) B, R₁ < DattaDiscord.mutualInfo (chanApplyId N θ) →
        DattaDiscord.mutualInfo (margBC θ) < R₂ →
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m, (code n).error N τ m ≤ ε := by sorry

end UnivCorrDetect
