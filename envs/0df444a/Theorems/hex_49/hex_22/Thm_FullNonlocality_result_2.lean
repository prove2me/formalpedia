-- Prove2me | Theorems.hex_49.hex_22.Thm_FullNonlocality_result_2
-- name    : FullNonlocality.result_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:01.662002+00:00
-- url     : https://prove2.me/theorems/4922cdac-c5c1-5a8e-8e1d-63e883302579
-- title:
--   Result 2 — every pure entangled state has a fully nonlocal $k$-copy state
-- statement:
--   Let $|\psi\rangle_{AB}\in\mathbb C^{\iota_A}\otimes\mathbb C^{\iota_B}$ be a unit vector of a finite-dimensional bipartite system that is entangled, i.e. not a product $|u\rangle\otimes|v\rangle$. Then there is an integer $k\ge1$ such that the $k$-copy state $|\psi\rangle_{AB}^{\otimes k}$, with Alice holding all $k$ A-systems and Bob all $k$ B-systems, is fully nonlocal.
--
--   Differences from the source:
--   - reading: "pure entangled bipartite state |ψ⟩_AB" → a unit vector on ιA × ιB (any finite dimensions) that is not a product u ⊗ v; reason: a pure state is entangled iff its Schmidt rank is ≥ 2 iff it is not a product; no Schmidt form or equal dimensions are assumed
--   - encoding: "there exists an integer k" and the k-copy state |ψ⟩^{⊗k}_{AB} → k ≥ 1 and the vector on (Fin k → ιA) × (Fin k → ιB) with entries ∏_t ψ(i_t, j_t); reason: k counts copies; Alice holds the A-factors, as in the proof (p. 7)
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Result 2, p. 6

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

namespace FullNonlocality

/-- Result 2 (arXiv:2604.26605v1, p. 6): for every pure entangled bipartite state `|ψ⟩_AB` of
finite-dimensional systems there is an integer `k ≥ 1` such that the `k`-copy state
`|ψ⟩_AB^{⊗k}` (Alice holding all `k` A-systems, Bob all `k` B-systems) is fully nonlocal. -/
theorem result_2 {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) (hψ : IsUnitVec ψ) (hent : ¬ IsProduct ψ) :
    ∃ k : ℕ, 1 ≤ k ∧ IsFullyNonlocalState (pureState (tensorPowBipartite ψ k)) := by sorry

end FullNonlocality
