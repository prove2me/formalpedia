-- Prove2me | Theorems.hex_52.hex_a3.Thm_WangWildeExactCost_eq_270_271
-- name    : WangWildeExactCost.eq_270_271
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:47.626155+00:00
-- url     : https://prove2.me/theorems/52a3bde2-96dd-54af-b95f-90fcc3441049
-- title:
--   Eqs. (270)-(271) — $E_{\rm PPT}(L_\eta)=E^{(p)}_{\rm PPT}(L_\eta)\ge\log_2\frac{1+\eta}{1-\eta}$ and $E_{\rm PPT}(A_G)=E^{(p)}_{\rm PPT}(A_G)\ge\log_2\frac{G+1}{G-1}$
-- statement:
--   For the pure-loss channel $L_\eta=L_{\eta,0}$ with $\eta\in(0,1)$ and the pure-amplifier channel $A_G=A_{G,0}$ with $G>1$,
--   $$E_{\rm PPT}(L_\eta)=E^{(p)}_{\rm PPT}(L_\eta)\ge\log_2\frac{1+\eta}{1-\eta},\qquad E_{\rm PPT}(A_G)=E^{(p)}_{\rm PPT}(A_G)\ge\log_2\frac{G+1}{G-1}.$$
--
--   Differences from the source:
--   - encoding: the channels L_{η,N_B}, A_{G,N_B}, T_ξ defined by the Heisenberg relations (240)-(242) with environment θ(N_B) (243) and Var x = Var p = ξ → any channel G on ℓ²(ℕ) (IsTraceClassChannel) whose action on characteristic functions χ_T(z) = Tr[T D(z)] is χ_T(√η z)e^{−(1−η)(N_B+1/2)|z|²}, χ_T(√G z)e^{−(G−1)(N_B+1/2)|z|²}, χ_T(z)e^{−ξ|z|²} respectively; reason: these are the characteristic-function forms of (240)-(242) (χ_θ(z) = e^{−(N_B+1/2)|z|²}; the noise (x+ip)/√2 with Var x = Var p = ξ multiplies χ by e^{−ξ|z|²}); the characteristic function determines a trace-class operator, so the predicate determines the channel, and it exists for the stated parameters
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: (n, M) sequential code with the last channel's memories A_nB_n trivial and exactness (156)-(160) / (162) → SeqCode with arbitrary final memories traced out; exactness IsExactSeq in the matrix-element form (156)-(160); reason: the paper notes the final memories can be taken trivial without loss of generality (p. 15): appending a partial trace (completely-PPT-preserving) maps one form to the other with the same M; (156) is the paper's definition and (162) is its stated equivalent
--   - encoding: E^(1)_PPT(N^{⊗n}) for the tensor-power channel N^{⊗n} → oneShotCostChoi (choiPow N n), the one-shot cost of the target Choi kernel (J^N)^{⊗n}; reason: Eq. (118) depends on N^{⊗n} only through N^{⊗n}(Γ_{R^nA^n}) = (J^N)^{⊗n} (Eqs. (115)-(116)); same value
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Eqs. (270)-(271), p. 24

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs
import Definitions.hex_68.hex_f3.Def_WangWildeExactCost_Channels

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Eqs. (270)-(271)** (arXiv:1809.09592v2, p. 24). For the pure-loss channel `L_η = L_{η,0}`,
`η ∈ (0,1)`, and the pure-amplifier channel `A_G = A_{G,0}`, `G > 1`:
`E_PPT(L_η) = E^{(p)}_PPT(L_η) ≥ log₂((1+η)/(1−η))` and
`E_PPT(A_G) = E^{(p)}_PPT(A_G) ≥ log₂((G+1)/(G−1))`. -/
theorem eq_270_271 :
    (∀ η : ℝ, 0 < η → η < 1 → ∀ G : Op ℕ → Op ℕ, IsThermalChannel η 0 G →
      seqCost G = parCost G ∧ ((Real.logb 2 ((1 + η) / (1 - η)) : ℝ) : EReal) ≤ parCost G) ∧
    (∀ g : ℝ, 1 < g → ∀ G : Op ℕ → Op ℕ, IsAmplifierChannel g 0 G →
      seqCost G = parCost G ∧ ((Real.logb 2 ((g + 1) / (g - 1)) : ℝ) : EReal) ≤ parCost G) := by sorry

end WangWildeExactCost
