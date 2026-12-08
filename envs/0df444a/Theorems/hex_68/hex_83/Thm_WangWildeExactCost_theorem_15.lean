-- Prove2me | Theorems.hex_68.hex_83.Thm_WangWildeExactCost_theorem_15
-- name    : WangWildeExactCost.theorem_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:09.789438+00:00
-- url     : https://prove2.me/theorems/6883e4e7-6ba5-51ca-bf25-4286e2f1f2bf
-- title:
--   Theorem 15 — SDP formula (120) for the one-shot exact PPT simulation cost $E^{(1)}_{\rm PPT}(N)$
-- statement:
--   The one-shot exact PPT-entanglement cost of a quantum channel $N_{A\to B}$ is
--   $$E^{(1)}_{\rm PPT}(N_{A\to B})=\inf_{m\in\mathbb Z^+,\,Q_{AB}\ge0}\Bigl\{\log_2m:\operatorname{Tr}_BQ_{AB}=1_A,\ -(m-1)Q_{AB}^{T_B}\le(J^N_{AB})^{T_B}\le(m+1)Q_{AB}^{T_B}\Bigr\}.$$
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: Tr_B Q = 1_A → for all a, a', the series Σ_b Q(a,b)(a',b) converges to δ_{aa'}; reason: the partial trace written entrywise with an explicit convergence statement; same instances
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Theorem 15, p. 12

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)
open scoped ENNReal

namespace WangWildeExactCost

/-- **Theorem 15** (arXiv:1809.09592v2, p. 12, Eq. (120)). For every channel `N_{A→B}`,
`E^{(1)}_PPT(N) = inf_{m ∈ ℤ⁺, Q ≥ 0} {log₂ m : Tr_B Q = 1_A,
−(m−1) Q^{T_B} ≤ (J^N)^{T_B} ≤ (m+1) Q^{T_B}}`. -/
theorem theorem_15 {A B : Type} [Countable A] [Countable B] (N : Op A → Op B) (hN : IsTraceClassChannel N) :
    oneShotCost N =
      ⨅ (m : ℕ) (Q : Op (A × B))
        (_ : 1 ≤ m ∧ IsPSD Q ∧
          (∀ a a' : A, HasSum (fun b : B => Q (a, b) (a', b)) (idOp A a a')) ∧
          KLE (-(((m : ℂ) - 1) • ptB Q)) (ptB (choi N)) ∧
          KLE (ptB (choi N)) (((m : ℂ) + 1) • ptB Q)),
        log2E (m : ℝ≥0∞) := by sorry

end WangWildeExactCost
