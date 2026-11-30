-- Prove2me | Theorems.hex_89.hex_6b.Thm_APFPaper5_K1_atomTable_le_diag
-- name    : APFPaper5.K1.atomTable_le_diag
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T14:47:56.614895+00:00
-- url     : https://prove2.me/theorems/896b50ae-7f0c-4b8f-9df8-24776fae2ee1
-- title:
--   atomTable le diag
-- statement:
--   Result: atomTable le diag. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem atomTable_le_diag {ι : Type uI} {W : Type uW} [Fintype W] (w : W → ℝ)
--       (hw : ∀ a, 0 ≤ w a) (mark : ι → W → Bool) (i j : ι) :
--       atomTable w mark i j ≤ atomTable w mark i i
--   ```
--
--   Module context and limits: Nonnegative Boolean record tables obey the three-index bound. The supplied turnTable violates it for 0<x<1 but at x=1/2 is realized on real combinations of classes. Index 0 is the middle index, with neighbours 1 and 2. No physical turn or state realization is derived.
--
--   Source scope parameters:
--
--   ```lean
--   universe uI uW
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K1_record_tables_and_turns:70; pullbacks v39; source SHA-256 38d1144a58ac211ab5939a800f24a312157f10856ffeb5fdd016b73ec8af01e6']

import Definitions.hex_ac.hex_f3.Def_APFPaper5_K1_record_tables_and_turns_Vocabulary
import Definitions.hex_36.hex_dc.Def_APFPaper5_K1_MarkTable
import Definitions.hex_5c.hex_39.Def_APFPaper5_K1_SourcePartyScore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option autoImplicit false
open APFPaper1 APFPaper1.Source

namespace APFPaper5.K1
end APFPaper5.K1
open APFPaper5
open APFPaper5.K1
universe uI uW

/-! ### Every table of a record ledger obeys a three-distinction bound -/

theorem APFPaper5.K1.atomTable_le_diag {ι : Type uI} {W : Type uW} [Fintype W] (w : W → ℝ)
    (hw : ∀ a, 0 ≤ w a) (mark : ι → W → Bool) (i j : ι) :
    atomTable w mark i j ≤ atomTable w mark i i := by sorry
