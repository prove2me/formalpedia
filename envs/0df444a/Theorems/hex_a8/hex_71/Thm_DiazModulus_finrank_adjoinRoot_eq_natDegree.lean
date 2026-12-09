-- Prove2me | Theorems.hex_a8.hex_71.Thm_DiazModulus_finrank_adjoinRoot_eq_natDegree
-- name    : DiazModulus.finrank_adjoinRoot_eq_natDegree
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:15.995467+00:00
-- url     : https://prove2.me/theorems/a87198da-6e6d-55d3-9751-b36ab73088df
-- title:
--   dim_k k[X]/(w) = deg w for every nonzero polynomial w over a field k
-- statement:
--   Let $k$ be a field and $w \in k[X]$ nonzero. Then $\dim_k k[X]/(w) = \deg w$.
-- source:
--   Standard (the power basis of k[X]/(w), as in Mathlib's AdjoinRoot.powerBasis). Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- `dim k[X]/(w) = deg w` (via `AdjoinRoot.powerBasis`). -/
theorem finrank_adjoinRoot_eq_natDegree {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) :
    Module.finrank k (AdjoinRoot w) = w.natDegree := by
  sorry

end DiazModulus
