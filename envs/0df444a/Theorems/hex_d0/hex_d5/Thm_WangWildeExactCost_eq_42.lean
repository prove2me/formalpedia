-- Prove2me | Theorems.hex_d0.hex_d5.Thm_WangWildeExactCost_eq_42
-- name    : WangWildeExactCost.eq_42
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:54.585552+00:00
-- url     : https://prove2.me/theorems/d0d52abb-4ba8-5967-a1b7-43a8bc2cd38b
-- title:
--   Eq. (42) — $E_{\rm PPT}(\rho^G)=E_N(\rho^G)$ for every bosonic Gaussian state
-- statement:
--   For every bosonic Gaussian state $\rho^G_{AB}$ of finitely many modes (Alice's modes $A$, Bob's modes $B$), $E_{\rm PPT}(\rho^G_{AB})=E_N(\rho^G_{AB})$.
--
--   Differences from the source:
--   - encoding: bosonic Gaussian state ρ^G_AB → a published State on the Fock space ℓ²(ℕ^{A⊔B}) with PPTCost.IsGaussianState, regrouped as a kernel on ℓ²(ℕ^A) ⊗ ℓ²(ℕ^B) (splitModes); reason: finitely many modes split between Alice and Bob; Gaussian = Gaussian characteristic function, any first moments; same instances
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Eq. (42), p. 6

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs
import Definitions.hex_68.hex_f3.Def_WangWildeExactCost_Channels
import Definitions.hex_75.hex_ce.Def_PPTCost_Gaussian

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Eq. (42)** (arXiv:1809.09592v2, p. 6). For every bosonic Gaussian state `ρ^G_{AB}` of finitely
many modes (Alice's modes `A`, Bob's modes `B`), `E_PPT(ρ^G) = E_N(ρ^G)`. -/
theorem eq_42 {A B : Type} [Fintype A] [Fintype B]
    (ρ : QAlgorithms.Papers.Independent.Dependency50.P33.State (A ⊕ B → ℕ))
    (hG : PPTCost.IsGaussianState ρ) :
    stateCost (splitModes ρ.coefficients) = logNeg (splitModes ρ.coefficients) := by sorry

end WangWildeExactCost
