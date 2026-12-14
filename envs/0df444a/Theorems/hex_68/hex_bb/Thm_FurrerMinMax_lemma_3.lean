-- Prove2me | Theorems.hex_68.hex_bb.Thm_FurrerMinMax_lemma_3
-- name    : FurrerMinMax.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:48.967904+00:00
-- url     : https://prove2.me/theorems/68bbb692-c737-5f14-91d9-875feaacbd3e
-- title:
--   Lemma 3: $STS^\dagger\ge0$ for $T\ge0$
-- statement:
--   Let $H$ be a separable Hilbert space. If $T\in L^+(H)$, i.e. $T$ is a positive bounded operator, then $STS^\dagger\in L^+(H)$ for every $S\in L(H)$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
-- source:
--   arXiv:1004.1386v2, Lemma 3, p. 13

import Mathlib
import Definitions.hex_ab.hex_a1.Def_FurrerMinMax_Operators

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Lemma 3 (arXiv:1004.1386v2, p. 13). If `T ∈ L⁺(H)` (`T ≥ 0`), then `S T S† ≥ 0` for every
bounded operator `S` on the separable Hilbert space `H = ℓ²(ι)`. -/
theorem lemma_3 {ι : Type*} [Countable ι] (T S : Op ι) (hT : 0 ≤ T) :
    0 ≤ S * T * star S := by sorry

end FurrerMinMax
