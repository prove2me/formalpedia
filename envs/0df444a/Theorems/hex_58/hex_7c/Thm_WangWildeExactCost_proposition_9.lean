-- Prove2me | Theorems.hex_58.hex_7c.Thm_WangWildeExactCost_proposition_9
-- name    : WangWildeExactCost.proposition_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:59.43808+00:00
-- url     : https://prove2.me/theorems/587c63fb-b20e-5c23-8cc4-44cf446f8c70
-- title:
--   Proposition 9 — amortization does not increase $E_\kappa$: $E^A_\kappa(N)=E_\kappa(N)$
-- statement:
--   Let $N_{A\to B}$ be a quantum channel. Then $E^A_\kappa(N_{A\to B})=E_\kappa(N_{A\to B})$, where $E^A_\kappa(N)=\sup_{\rho_{A'AB'}}[E_\kappa(N(\rho_{A'AB'}))-E_\kappa(\rho_{A'AB'})]$ over all states with $A'$, $B'$ arbitrary (Definition 3).
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - encoding: the difference E_κ(N(ρ)) − E_κ(ρ) in (73), undefined when E_κ(ρ) = ∞ → EReal subtraction, under which a state with E_κ(ρ) = ⊤ contributes ⊥; reason: such states never raise a supremum; the paper's difference is only meaningful for E_κ(ρ) < ∞
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Proposition 9, p. 9

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Proposition 9** (arXiv:1809.09592v2, p. 9, Eq. (74)). For every channel `N_{A→B}`,
`E_κ^A(N) = E_κ(N)`. -/
theorem proposition_9 {A B : Type} [Countable A] [Countable B] (N : Op A → Op B) (hN : IsTraceClassChannel N) :
    amortizedKappa N = kappaChannel N := by sorry

end WangWildeExactCost
