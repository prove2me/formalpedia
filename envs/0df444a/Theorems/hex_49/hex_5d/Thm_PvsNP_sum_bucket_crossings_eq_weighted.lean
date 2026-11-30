-- Prove2me | Theorems.hex_49.hex_5d.Thm_PvsNP_sum_bucket_crossings_eq_weighted
-- name    : PvsNP.sum_bucket_crossings_eq_weighted
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T22:14:51.610168+00:00
-- url     : https://prove2.me/theorems/495d2ccf-09ed-46c1-966f-c73a4ff7a237
-- title:
--   Occupancy-weighted boundary counts for shifted buckets
-- statement:
--   For each of finitely many edges, specify a base position, a segment length at most the bucket width, and a crossing multiplicity. Shift all bucket partitions by the same phase. The total preserved crossing multiplicity, summed over all phases, is the sum over edges of segment length times crossing multiplicity.
-- source:
--   Original finite counting lemma for occupancy-weighted work-window replay.

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

theorem PvsNP.sum_bucket_crossings_eq_weighted {Edge : Type*} (edges : Finset Edge)
    (width : ℕ) (base load crossings : Edge → ℕ) (positive : 0 < width)
    (short : ∀ e ∈ edges, load e ≤ width) :
    (∑ shift : Fin width, ∑ e ∈ edges,
      if (base e + shift.val) / width < (base e + shift.val + load e) / width
      then crossings e else 0) = ∑ e ∈ edges, load e * crossings e := by sorry
