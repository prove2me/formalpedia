-- Prove2me | Theorems.hex_a9.hex_33.Thm_WangWildeExactCost_theorem_17
-- name    : WangWildeExactCost.theorem_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:50.494458+00:00
-- url     : https://prove2.me/theorems/a93310a2-75e1-56f6-a195-7c2eab131bcd
-- title:
--   Theorem 17 (Exact parallel cost) — $E^{(p)}_{\rm PPT}(N)=E_\kappa(N)$ for every channel
-- statement:
--   Let $N_{A\to B}$ be a quantum channel between separable Hilbert spaces. Then the exact parallel entanglement cost equals its κ-entanglement:
--   $$E^{(p)}_{\rm PPT}(N_{A\to B})=\limsup_{n\to\infty}\frac1nE^{(1)}_{\rm PPT}(N^{\otimes n})=E_\kappa(N_{A\to B}),$$
--   with $E^{(1)}_{\rm PPT}$ the one-shot exact PPT simulation cost (Eq. (118)).
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: E^(1)_PPT(N^{⊗n}) for the tensor-power channel N^{⊗n} → oneShotCostChoi (choiPow N n), the one-shot cost of the target Choi kernel (J^N)^{⊗n}; reason: Eq. (118) depends on N^{⊗n} only through N^{⊗n}(Γ_{R^nA^n}) = (J^N)^{⊗n} (Eqs. (115)-(116)); same value
--   - encoding: H_A a (nonzero) separable Hilbert space carrying the input states of the channel → [Nonempty A]; reason: on the zero space there are no states; the Lean conventions would give E_κ = ⊥ there, a case the paper never considers
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Theorem 17 (Exact parallel cost), p. 15

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Theorem 17 (Exact parallel cost)** (arXiv:1809.09592v2, p. 15, Eq. (150)). For every quantum
channel `N_{A→B}` between separable Hilbert spaces, `E^{(p)}_PPT(N) = E_κ(N)`. -/
theorem theorem_17 {A B : Type} [Countable A] [Countable B] [Nonempty A] (N : Op A → Op B)
    (hN : IsTraceClassChannel N) :
    parCost N = kappaChannel N := by sorry

end WangWildeExactCost
