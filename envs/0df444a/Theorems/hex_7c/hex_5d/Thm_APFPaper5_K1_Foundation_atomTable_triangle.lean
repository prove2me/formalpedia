-- Prove2me | Theorems.hex_7c.hex_5d.Thm_APFPaper5_K1_Foundation_atomTable_triangle
-- name    : APFPaper5.K1.Foundation.atomTable_triangle
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-02T22:00:31.712915+00:00
-- url     : https://prove2.me/theorems/7c5de9fb-938d-5d25-809e-ff8093cfced1
-- title:
--   Three overlaps in one kept-record table
-- statement:
--   For a finite set of records with nonnegative weights, write G(i,j) for the total weight of records marked by both i and j. For any three indices, G(i,j)+G(i,k)−G(j,k) ≤ G(i,i). In the original occupant’s finite, injectively indexed selection of tested distinctions, the records are those kept by its whole protocol, the marks are their actual party relations, and each record has the context price.
-- source:
--   ['Theorems.Thm_APFPaper5_K1_record_tables_and_turns:59; pullbacks v39; source SHA-256 38d1144a58ac211ab5939a800f24a312157f10856ffeb5fdd016b73ec8af01e6']

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFOccupantScore.APFPaper5.K1
universe uI uW

theorem APFPaper5.K1.Foundation.atomTable_triangle {ι : Type uI} {W : Type uW} [Fintype W] (w : W → ℝ)
    (hw : ∀ a, 0 ≤ w a) (mark : ι → W → Bool) (i j k : ι) :
    atomTable w mark i j + atomTable w mark i k - atomTable w mark j k ≤ atomTable w mark i i := by sorry
