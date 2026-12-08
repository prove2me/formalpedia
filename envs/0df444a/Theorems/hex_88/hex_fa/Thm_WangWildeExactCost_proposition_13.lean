-- Prove2me | Theorems.hex_88.hex_fa.Thm_WangWildeExactCost_proposition_13
-- name    : WangWildeExactCost.proposition_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:00.180411+00:00
-- url     : https://prove2.me/theorems/88faccd3-d455-585f-8d58-8043a2bf707b
-- title:
--   Proposition 13 (Faithfulness) — $E_\kappa(N)\ge0$, with equality iff $N$ is PPT entanglement binding
-- statement:
--   Let $N_{A\to B}$ be a quantum channel. Then $E_\kappa(N_{A\to B})\ge0$, and $E_\kappa(N_{A\to B})=0$ if and only if $N_{A\to B}$ is a PPT entanglement binding channel, i.e. $N(\rho_{RA})$ is PPT for every state $\rho_{RA}$ with an arbitrary reference $R$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - encoding: H_A a (nonzero) separable Hilbert space carrying the input states of the channel → [Nonempty A]; reason: on the zero space there are no states; the Lean conventions would give E_κ = ⊥ there, a case the paper never considers
--   - reading: PPT entanglement binding channel [HHH00] → IsPPTBinding: N(ρ_RA) has positive partial transpose for every state ρ_RA, R any separable system; reason: this is the characterization the proof uses (p. 11)
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Proposition 13 (Faithfulness), p. 11

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Proposition 13 (Faithfulness)** (arXiv:1809.09592v2, p. 11). For every channel `N_{A→B}`,
`E_κ(N) ≥ 0`, and `E_κ(N) = 0` iff `N` is a PPT entanglement binding channel. -/
theorem proposition_13 {A B : Type} [Countable A] [Countable B] [Nonempty A] (N : Op A → Op B)
    (hN : IsTraceClassChannel N) :
    0 ≤ kappaChannel N ∧ (kappaChannel N = 0 ↔ IsPPTBinding N) := by sorry

end WangWildeExactCost
