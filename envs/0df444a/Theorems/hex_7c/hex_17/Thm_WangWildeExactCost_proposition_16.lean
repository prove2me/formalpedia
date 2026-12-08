-- Prove2me | Theorems.hex_7c.hex_17.Thm_WangWildeExactCost_proposition_16
-- name    : WangWildeExactCost.proposition_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:00.630137+00:00
-- url     : https://prove2.me/theorems/7c17c12a-4af4-544e-be4b-23c6011c4e0c
-- title:
--   Proposition 16 — $\log_2(2^{E_\kappa(N)}-1)\le E^{(1)}_{\rm PPT}(N)\le\log_2(2^{E_\kappa(N)}+2)$
-- statement:
--   Let $N_{A\to B}$ be a quantum channel. Then
--   $$\log_2\bigl(2^{E_\kappa(N)}-1\bigr)\ \le\ E^{(1)}_{\rm PPT}(N_{A\to B})\ \le\ \log_2\bigl(2^{E_\kappa(N)}+2\bigr).$$
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: 2^{E_κ(N)} and log₂ at the boundary → exp2E : EReal → [0,∞] (2^⊤ = ⊤) and log2E (log₂ 0 = ⊥), with truncated subtraction in [0,∞]; reason: E_κ(N) ≥ 0 so 2^{E_κ} − 1 ≥ 0 is never truncated; the lower bound is −∞ when E_κ(N) = 0, as the printed formula gives
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Proposition 16, p. 14

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Proposition 16** (arXiv:1809.09592v2, p. 14, Eq. (147)). For every channel `N_{A→B}`,
`log₂(2^{E_κ(N)} − 1) ≤ E^{(1)}_PPT(N) ≤ log₂(2^{E_κ(N)} + 2)`. -/
theorem proposition_16 {A B : Type} [Countable A] [Countable B] (N : Op A → Op B) (hN : IsTraceClassChannel N) :
    log2E (exp2E (kappaChannel N) - 1) ≤ oneShotCost N ∧
      oneShotCost N ≤ log2E (exp2E (kappaChannel N) + 2) := by sorry

end WangWildeExactCost
