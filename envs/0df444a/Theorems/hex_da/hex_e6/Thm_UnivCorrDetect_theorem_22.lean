-- Prove2me | Theorems.hex_da.hex_e6.Thm_UnivCorrDetect_theorem_22
-- name    : UnivCorrDetect.theorem_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:50.088946+00:00
-- url     : https://prove2.me/theorems/dae6fcd9-2458-549f-b381-d9c2c24e2f83
-- title:
--   Theorem 22 — universal entanglement-assisted Marton inner bound for $L$-receiver quantum broadcast channels
-- statement:
--   Let $L\in\mathbb N$ and let $A$, $C_1,\dots,C_L$, $B_1,\dots,B_L$ be finite-dimensional systems. Fix a state $\theta_{AC_1\cdots C_L}$ and a rate tuple $(R_1,\dots,R_L)$. There is a sequence of entanglement-assisted codes for $n$ uses of an $L$-receiver broadcast channel, with $\lceil2^{nR_l}\rceil$ messages for receiver $l$. It depends on $\theta$, on the rates, and on the values $v_l=I(B_l:C_l)_{N(\theta)}$, of which the sender and receivers are informed. Formally the family is indexed by a vector $v\in\mathbb R^L$; the total correlations $I[S]_\theta$ are functions of $\theta$. Take any broadcast channel $N:\mathcal D(\mathcal H_A)\to\mathcal D(\mathcal H_{B_1}\otimes\cdots\otimes\mathcal H_{B_L})$ with
--   $$0<R_l<I(B_l:C_l)_{N(\theta)}\ \ \forall l\in[L]\ \ (115),\qquad \sum_{l\in S}R_l<\sum_{l\in S}I(B_l:C_l)_{N(\theta)}-I[S]_\theta\ \ \forall\,\emptyset\ne S\subseteq[L]\ \ (116).$$
--   Then for every $\varepsilon>0$, for all large $n$, the code at the true values $v$ has joint decoding error (Eq. (114)) at most $\varepsilon$ for every message tuple. Here $N(\theta)=(N\otimes\mathrm{id}_{C_1\cdots C_L})(\theta)$, $I(B_l:C_l)_{N(\theta)}$ is evaluated on its $B_lC_l$ marginal, and $I[S]_\theta$ is the total correlation (Eq. (6)) of the parties $C_l$, $l\in S$, of $\theta_{C_1\cdots C_L}$.
--
--   Differences from the source:
--   - reading: sender and receivers informed of the values {I(B_l:C_l)_{N(θ)}} and {I[S]_θ} → a code family indexed by n and a vector v ∈ ℝ^L, used at v_l = I(B_l:C_l)_{N(θ)}; I[S]_θ is a function of θ, which is fixed before the code; reason: the theorem allows the code to depend on these numbers and nothing else about N
--   - reading: rate R_l with 2^(n·rate) messages → ⌈2^(n·rate)⌉ messages (msgCount); reason: rates are real; the ceiling gives at least 2^(n·rate) messages and agrees whenever 2^(n·rate) is an integer
--   - generalization: L receivers (the paper emphasises L ≥ 2) → any L ∈ ℕ; reason: the statement for a given L is the instance; L = 1 is the setting of Theorem 16 and L = 0 is trivial
--   - reading: shared states {θ_{E_lC_l}} in the need-to-know list → the code's shared states are part of the code (Definition 21); reason: the proof uses copies of a purification of θ_{C_l}; the printed list repeats {I(B_l:C_l)_{N(θ)}} twice (typesetting duplicate, no content)
--   - encoding: ∅ ≠ S ⊂ [L] → S : Finset (Fin L) with S.Nonempty; reason: same index sets
--   - encoding: I[S]_θ := D(θ_{C_S}‖⊗_{l∈S} θ_{C_l}) (Eq. (6)) → Σ_{l∈S} S(C_l) − S(C_S) (totalCorrelation); reason: the paper's own identity (6); equal for every state
--   - encoding: CPTP maps → Kraus families (published WildeQIT.QChannel); reason: Choi–Kraus theorem: the same class of maps in finite dimension
--   - encoding: I(A:B)_ρ := D(ρ_AB‖ρ_A⊗ρ_B) (Eq. (5)) → S(A)+S(B)−S(AB) in bits (published DattaDiscord.mutualInfo); reason: the paper's own identity (5); equal for every state
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Theorem 22, p. 23

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic
import Definitions.hex_69.hex_8b.Def_UnivCorrDetect_Correlations
import Definitions.hex_2a.hex_e0.Def_UnivCorrDetect_BroadcastCode
import Definitions.hex_8e.hex_0c.Def_DattaDiscord_mutualInfo

namespace UnivCorrDetect

/-- arXiv:2609.29954v1, Theorem 22, p. 23. Universal entanglement-assisted Marton inner bound: fix
`L` receivers, finite systems `A`, `C_1, …, C_L`, `B_1, …, B_L`, a state `θ_{AC_1⋯C_L}` and a rate
tuple `(R_1, …, R_L)`. There is a sequence of entanglement-assisted codes for the `L`-receiver
broadcast channel with `⌈2^{nR_l}⌉` messages for receiver `l`, depending on `θ`, the rates and the
values `v_l = I(B_l:C_l)_{N(θ)}` (the code family is indexed by the vector `v`; the total
correlations `I[S]_θ` are functions of `θ`) but not otherwise on the channel, such that for every
broadcast channel `N : D(H_A) → D(H_{B_1} ⊗ ⋯ ⊗ H_{B_L})` with
`0 < R_l < I(B_l:C_l)_{N(θ)}` for every `l` (Eq. (115)) and
`Σ_{l∈S} R_l < Σ_{l∈S} I(B_l:C_l)_{N(θ)} − I[S]_θ` for every nonempty `S ⊆ [L]` (Eq. (116)), the
joint decoding error (Eq. (114)) of every message tuple tends to `0`. Here
`N(θ) = (N ⊗ id_{C_1⋯C_L})(θ)` and `I[S]_θ` is the total correlation (Eq. (6)) of the parties
`C_l`, `l ∈ S`, of `θ_{C_1⋯C_L}`. -/
theorem theorem_22 (L : ℕ) (A : Type) [Fintype A] [DecidableEq A] (C : Fin L → Type)
    [∀ l, Fintype (C l)] [∀ l, DecidableEq (C l)] (B : Fin L → Type) [∀ l, Fintype (B l)]
    [∀ l, DecidableEq (B l)] (θ : Matrix (A × (∀ l, C l)) (A × (∀ l, C l)) ℂ)
    (hθ : QAlgorithms.IsDensityMatrix θ) (R : Fin L → ℝ) :
    ∃ code : (n : ℕ) → (Fin L → ℝ) → BroadcastCode A B n (fun l => msgCount (R l) n),
      ∀ N : WildeQIT.QChannel A (∀ l, B l),
        let v : Fin L → ℝ := fun l => DattaDiscord.mutualInfo (pairMarginal l (chanApplyId N θ))
        (∀ l, 0 < R l ∧ R l < v l) →
        (∀ S : Finset (Fin L), S.Nonempty →
          ∑ l ∈ S, R l < ∑ l ∈ S, v l - totalCorrelation S (QAlgorithms.traceLeft θ)) →
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m, (code n v).error N m ≤ ε := by sorry

end UnivCorrDetect
