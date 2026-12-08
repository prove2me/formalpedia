-- Prove2me | Theorems.hex_61.hex_45.Thm_WangWildeExactCost_proposition_11
-- name    : WangWildeExactCost.proposition_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:01.701489+00:00
-- url     : https://prove2.me/theorems/61453b37-1e62-56ce-9eb9-9d856daa668e
-- title:
--   Proposition 11 (Additivity) — $E_\kappa(N\otimes M)=E_\kappa(N)+E_\kappa(M)$
-- statement:
--   For quantum channels $N_{A\to B}$ and $M_{A'\to B'}$,
--   $$E_\kappa(N_{A\to B}\otimes M_{A'\to B'})=E_\kappa(N_{A\to B})+E_\kappa(M_{A'\to B'}),$$
--   where $N\otimes M$ acts on Alice's $AA'$ and outputs Bob's $BB'$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Proposition 11 (Additivity), p. 10

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Proposition 11 (Additivity)** (arXiv:1809.09592v2, p. 10, Eq. (90)). For channels `N_{A→B}` and
`M_{A'→B'}`, `E_κ(N ⊗ M) = E_κ(N) + E_κ(M)`. -/
theorem proposition_11 {A B : Type} [Countable A] [Countable B] {A' B' : Type} [Countable A'] [Countable B']
    (N : Op A → Op B) (hN : IsTraceClassChannel N) (M : Op A' → Op B')
    (hM : IsTraceClassChannel M) :
    kappaChannel (chanTensor N M) = kappaChannel N + kappaChannel M := by sorry

end WangWildeExactCost
