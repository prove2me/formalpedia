-- Prove2me | Theorems.hex_68.hex_40.Thm_WangWildeExactCost_proposition_8
-- name    : WangWildeExactCost.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:01.638366+00:00
-- url     : https://prove2.me/theorems/6840c7c1-7758-5810-86f0-ca1c85922bac
-- title:
--   Proposition 8 (Amortization inequality) — $E_\kappa(N(\rho_{A'AB'}))\le E_\kappa(N)+E_\kappa(\rho_{A'AB'})$
-- statement:
--   Let $\rho_{A'AB'}$ be a quantum state acting on a separable Hilbert space (Alice holds $A'A$, Bob holds $B'$) and $N_{A\to B}$ a quantum channel. Then the amortization inequality (53) holds, in its additive form (54):
--   $$E_\kappa(N_{A\to B}(\rho_{A'AB'}))\ \le\ E_\kappa(N_{A\to B})+E_\kappa(\rho_{A'AB'}),$$
--   the output being cut as $A'|BB'$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - encoding: E_κ(N(ρ)) − E_κ(ρ) ≤ E_κ(N) (53) → E_κ(N(ρ)) ≤ E_κ(N) + E_κ(ρ) (the paper's (54)); reason: (54) is the paper's own rewriting; it avoids ∞ − ∞ and agrees with (53) whenever E_κ(ρ) < ∞
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Proposition 8 (Amortization inequality), p. 8

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Proposition 8 (Amortization inequality)** (arXiv:1809.09592v2, p. 8, Eqs. (53)-(54)). For every
state `ρ_{A'AB'}` on a separable Hilbert space and every channel `N_{A→B}`,
`E_κ(N(ρ_{A'AB'})) ≤ E_κ(N) + E_κ(ρ_{A'AB'})`, the additive form (54) of (53). -/
theorem proposition_8 {A B : Type} [Countable A] [Countable B] {A' B' : Type} [Countable A'] [Countable B']
    (N : Op A → Op B) (hN : IsTraceClassChannel N) (ρ : Op ((A' × A) × B')) (hρ : IsDensity ρ) :
    kappaState (applyMid N ρ) ≤ kappaChannel N + kappaState ρ := by sorry

end WangWildeExactCost
