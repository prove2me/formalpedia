-- Prove2me | Theorems.hex_bf.hex_e6.Thm_WangWildeExactCost_theorem_21
-- name    : WangWildeExactCost.theorem_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:00.591169+00:00
-- url     : https://prove2.me/theorems/bfe64835-5668-5e52-922a-6fdf099681d2
-- title:
--   Theorem 21 — for resource-seizable PPT-simulable channels $E_{\rm PPT}(N)=E^{(p)}_{\rm PPT}(N)=E_\kappa(N)=E_{\rm PPT}(\omega)=E_\kappa(\omega)$
-- statement:
--   Let $N_{A\to B}$ be a PPT-simulable channel with associated resource state $\omega_{A'B'}$ (Definition 4) that is moreover resource-seizable (Definition 5). Then
--   $$E_{\rm PPT}(N_{A\to B})=E^{(p)}_{\rm PPT}(N_{A\to B})=E_\kappa(N_{A\to B})=E_{\rm PPT}(\omega_{A'B'})=E_\kappa(\omega_{A'B'}),$$
--   where $E_{\rm PPT}(\omega)$ is the exact PPT entanglement cost of the state (Eq. (21)). In Lean, `IsResourceSeizable N ω` contains PPT-simulability.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: (n, M) sequential code with the last channel's memories A_nB_n trivial and exactness (156)-(160) / (162) → SeqCode with arbitrary final memories traced out; exactness IsExactSeq in the matrix-element form (156)-(160); reason: the paper notes the final memories can be taken trivial without loss of generality (p. 15): appending a partial trace (completely-PPT-preserving) maps one form to the other with the same M; (156) is the paper's definition and (162) is its stated equivalent
--   - encoding: E^(1)_PPT(N^{⊗n}) for the tensor-power channel N^{⊗n} → oneShotCostChoi (choiPow N n), the one-shot cost of the target Choi kernel (J^N)^{⊗n}; reason: Eq. (118) depends on N^{⊗n} only through N^{⊗n}(Γ_{R^nA^n}) = (J^N)^{⊗n} (Eqs. (115)-(116)); same value
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Theorem 21, p. 20

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Theorem 21** (arXiv:1809.09592v2, p. 20, Eqs. (200)-(201)). If `N_{A→B}` is PPT-simulable with
resource state `ω_{A'B'}` and resource-seizable (Definitions 4-5), then
`E_PPT(N) = E^{(p)}_PPT(N) = E_κ(N) = E_PPT(ω) = E_κ(ω)`. -/
theorem theorem_21 {A B A' B' : Type} [Countable A] [Countable B] [Countable A'] [Countable B']
    (N : Op A → Op B) (hN : IsTraceClassChannel N) (ω : Op (A' × B'))
    (hseize : IsResourceSeizable N ω) :
    seqCost N = parCost N ∧ parCost N = kappaChannel N ∧ kappaChannel N = stateCost ω ∧
      stateCost ω = kappaState ω := by sorry

end WangWildeExactCost
