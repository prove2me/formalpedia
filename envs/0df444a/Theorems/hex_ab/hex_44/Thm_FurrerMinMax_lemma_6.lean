-- Prove2me | Theorems.hex_ab.hex_44.Thm_FurrerMinMax_lemma_6
-- name    : FurrerMinMax.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:52.649374+00:00
-- url     : https://prove2.me/theorems/ab44e1f2-bf3c-53cb-a12e-df520e73fb28
-- title:
--   Lemma 6: $P_k^A\otimes P_k^B\to\mathrm{id}_{AB}$ strongly (corrected: $k\to\infty$)
-- statement:
--   Let $H_A,H_B$ be separable Hilbert spaces. If sequences of projectors $P^A_k$ on $H_A$ and $P^B_k$ on $H_B$ converge to the identity in the strong operator topology, then $P^A_k\otimes P^B_k$ converges to $\mathrm{id}_{AB}$ in the strong operator topology of $L(H_A\otimes H_B)$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - correction: convergence in the weak/strong operator topology defined with lim_{k→0} (p. 3) → limits as k → ∞ (WOTTendsto, SOTTendsto use Filter.atTop); reason: typo: the sequences are indexed by k ∈ ℕ, p. 4 says "as k → ∞" and Proposition 1 writes lim_{k→∞}; a limit k → 0 of a sequence is meaningless
-- source:
--   arXiv:1004.1386v2, Lemma 6, p. 13

import Mathlib
import Definitions.hex_ab.hex_a1.Def_FurrerMinMax_Operators

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Lemma 6 (arXiv:1004.1386v2, p. 13). If projectors `P_k^A` on `H_A` and `P_k^B` on `H_B` converge to
the identity in the strong operator topology, then `P_k^A ⊗ P_k^B → id_AB` strongly on
`H_A ⊗ H_B`. -/
theorem lemma_6 {α β : Type*} [Countable α] [Countable β] (PA : ℕ → Op α) (PB : ℕ → Op β)
    (hPA : ∀ k, IsStarProjection (PA k)) (hPB : ∀ k, IsStarProjection (PB k))
    (hA : SOTTendsto PA 1) (hB : SOTTendsto PB 1) :
    SOTTendsto (fun k => kron (PA k) (PB k)) 1 := by sorry

end FurrerMinMax
