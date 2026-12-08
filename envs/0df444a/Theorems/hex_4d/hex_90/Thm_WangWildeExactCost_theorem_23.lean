-- Prove2me | Theorems.hex_4d.hex_90.Thm_WangWildeExactCost_theorem_23
-- name    : WangWildeExactCost.theorem_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:00.222572+00:00
-- url     : https://prove2.me/theorems/4d90189c-02d8-56df-bd4c-39087184515e
-- title:
--   Theorem 23 — exact costs of thermal, amplifier and additive-noise channels equal the Holevo–Werner formulas
-- statement:
--   For a thermal channel $L_{\eta,N_B}$ with $\eta\in(0,1)$ and $N_B\in(0,\eta/(1-\eta))$, an amplifier channel $A_{G,N_B}$ with $G>1$ and $N_B\in(0,1/(G-1))$, and an additive-noise channel $T_\xi$ with $\xi\in(0,1]$:
--   $$E_{\rm PPT}(L_{\eta,N_B})=E^{(p)}_{\rm PPT}(L_{\eta,N_B})=\log_2\frac{1+\eta}{(1-\eta)(2N_B+1)},$$
--   $$E_{\rm PPT}(A_{G,N_B})=E^{(p)}_{\rm PPT}(A_{G,N_B})=\log_2\frac{G+1}{(G-1)(2N_B+1)},$$
--   $$E_{\rm PPT}(T_\xi)=E^{(p)}_{\rm PPT}(T_\xi)=\log_2(1/\xi).$$
--   Each channel is any channel on $\ell^2(\mathbb N)$ acting on characteristic functions as in Eqs. (240)-(243) (`IsThermalChannel`, `IsAmplifierChannel`, `IsAdditiveNoiseChannel`).
--
--   Differences from the source:
--   - encoding: the channels L_{η,N_B}, A_{G,N_B}, T_ξ defined by the Heisenberg relations (240)-(242) with environment θ(N_B) (243) and Var x = Var p = ξ → any channel G on ℓ²(ℕ) (IsTraceClassChannel) whose action on characteristic functions χ_T(z) = Tr[T D(z)] is χ_T(√η z)e^{−(1−η)(N_B+1/2)|z|²}, χ_T(√G z)e^{−(G−1)(N_B+1/2)|z|²}, χ_T(z)e^{−ξ|z|²} respectively; reason: these are the characteristic-function forms of (240)-(242) (χ_θ(z) = e^{−(N_B+1/2)|z|²}; the noise (x+ip)/√2 with Var x = Var p = ξ multiplies χ by e^{−ξ|z|²}); the characteristic function determines a trace-class operator, so the predicate determines the channel, and it exists for the stated parameters
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: (n, M) sequential code with the last channel's memories A_nB_n trivial and exactness (156)-(160) / (162) → SeqCode with arbitrary final memories traced out; exactness IsExactSeq in the matrix-element form (156)-(160); reason: the paper notes the final memories can be taken trivial without loss of generality (p. 15): appending a partial trace (completely-PPT-preserving) maps one form to the other with the same M; (156) is the paper's definition and (162) is its stated equivalent
--   - encoding: E^(1)_PPT(N^{⊗n}) for the tensor-power channel N^{⊗n} → oneShotCostChoi (choiPow N n), the one-shot cost of the target Choi kernel (J^N)^{⊗n}; reason: Eq. (118) depends on N^{⊗n} only through N^{⊗n}(Γ_{R^nA^n}) = (J^N)^{⊗n} (Eqs. (115)-(116)); same value
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Theorem 23, p. 23

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs
import Definitions.hex_68.hex_f3.Def_WangWildeExactCost_Channels

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Theorem 23** (arXiv:1809.09592v2, p. 23, Eqs. (244)-(246)). For the thermal channel `L_{η,N_B}`,
`η ∈ (0,1)`, `N_B ∈ (0, η/(1−η))`; the amplifier channel `A_{G,N_B}`, `G > 1`,
`N_B ∈ (0, 1/(G−1))`; and the additive-noise channel `T_ξ`, `ξ ∈ (0,1]`:
`E_PPT = E^{(p)}_PPT = log₂((1+η)/((1−η)(2N_B+1)))`, `log₂((G+1)/((G−1)(2N_B+1)))`, `log₂(1/ξ)`. -/
theorem theorem_23 :
    (∀ η NB : ℝ, 0 < η → η < 1 → 0 < NB → NB < η / (1 - η) →
      ∀ G : Op ℕ → Op ℕ, IsThermalChannel η NB G →
        seqCost G = parCost G ∧
          parCost G = ((Real.logb 2 ((1 + η) / ((1 - η) * (2 * NB + 1))) : ℝ) : EReal)) ∧
    (∀ g NB : ℝ, 1 < g → 0 < NB → NB < 1 / (g - 1) →
      ∀ G : Op ℕ → Op ℕ, IsAmplifierChannel g NB G →
        seqCost G = parCost G ∧
          parCost G = ((Real.logb 2 ((g + 1) / ((g - 1) * (2 * NB + 1))) : ℝ) : EReal)) ∧
    (∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
      ∀ G : Op ℕ → Op ℕ, IsAdditiveNoiseChannel ξ G →
        seqCost G = parCost G ∧ parCost G = ((Real.logb 2 (1 / ξ) : ℝ) : EReal)) := by sorry

end WangWildeExactCost
