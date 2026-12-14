-- Prove2me | Theorems.hex_59.hex_11.Thm_FurrerMinMax_lemma_4
-- name    : FurrerMinMax.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:50.360365+00:00
-- url     : https://prove2.me/theorems/59113d5b-338a-5fa1-bd4a-f8ccba090d18
-- title:
--   Lemma 4: the positive cone is sequentially closed in the weak operator topology (corrected: $k\to\infty$)
-- statement:
--   Let $H$ be a separable Hilbert space. If $T_k\ge0$ for all $k$ and $T_k\to T$ in the weak operator topology ($\langle\chi|T_k|\psi\rangle\to\langle\chi|T|\psi\rangle$ for all $\chi,\psi$, as $k\to\infty$), then $T\ge0$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - correction: convergence in the weak/strong operator topology defined with lim_{k→0} (p. 3) → limits as k → ∞ (WOTTendsto, SOTTendsto use Filter.atTop); reason: typo: the sequences are indexed by k ∈ ℕ, p. 4 says "as k → ∞" and Proposition 1 writes lim_{k→∞}; a limit k → 0 of a sequence is meaningless
-- source:
--   arXiv:1004.1386v2, Lemma 4, p. 13

import Mathlib
import Definitions.hex_ab.hex_a1.Def_FurrerMinMax_Operators

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Lemma 4 (arXiv:1004.1386v2, p. 13). The positive cone `L⁺(H)` is sequentially closed in the weak
operator topology: if `T_k ≥ 0` for all `k` and `T_k → T` weakly (`k → ∞`), then `T ≥ 0`. -/
theorem lemma_4 {ι : Type*} [Countable ι] (T : ℕ → Op ι) (S : Op ι) (hT : ∀ k, 0 ≤ T k)
    (hconv : WOTTendsto T S) : 0 ≤ S := by sorry

end FurrerMinMax
