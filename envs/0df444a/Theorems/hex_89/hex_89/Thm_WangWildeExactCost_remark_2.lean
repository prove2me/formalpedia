-- Prove2me | Theorems.hex_89.hex_89.Thm_WangWildeExactCost_remark_2
-- name    : WangWildeExactCost.remark_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:23.884182+00:00
-- url     : https://prove2.me/theorems/8989bedf-3580-5567-8096-8fff5d380ea7
-- title:
--   Remark 2 — $E_\kappa(N)=Q_\Theta(N)$ for qubit-input qubit-output channels
-- statement:
--   For every qubit-input qubit-output quantum channel $N_{A\to B}$, $E_\kappa(N_{A\to B})=Q_\Theta(N_{A\to B})$.
--
--   Differences from the source:
--   - encoding: qubit systems → Fin 2; reason: same instances
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: ‖T_B ∘ N‖_⋄ → supremum of ‖(id_R ⊗ T_B ∘ N)(ρ_RA)‖₁ over separable R and states ρ_RA; reason: see QTheta; equals the diamond norm of the Hermiticity-preserving map T_B ∘ N
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Remark 2, p. 21

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Remark 2** (arXiv:1809.09592v2, p. 21, Eq. (220)). For every qubit-input qubit-output channel,
`E_κ(N) = Q_Θ(N)`. -/
theorem remark_2 (N : Op (Fin 2) → Op (Fin 2)) (hN : IsTraceClassChannel N) :
    kappaChannel N = QTheta N := by sorry

end WangWildeExactCost
