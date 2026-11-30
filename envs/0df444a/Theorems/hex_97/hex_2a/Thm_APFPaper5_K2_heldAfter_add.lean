-- Prove2me | Theorems.hex_97.hex_2a.Thm_APFPaper5_K2_heldAfter_add
-- name    : APFPaper5.K2.heldAfter_add
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T18:40:45.612441+00:00
-- url     : https://prove2.me/theorems/972af99e-703b-4f14-adbc-d3ea3c313461
-- title:
--   heldAfter add
-- statement:
--   Result: heldAfter add. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem heldAfter_add (sigma : ι → ι) (x x' : ι → ℝ) :
--       heldAfter sigma (x + x') = heldAfter sigma x + heldAfter sigma x'
--   ```
--
--   Module context and limits: The score uses a supplied table and precomposition of classes; side flips do not enter it. KeepsTable is an explicit hypothesis for inverse-as-adjoint and orientation results. The later author reading adopts preservation for holds but does not remove this Lean hypothesis or amend FOUNDATION_INPUTS.
--
--   Source scope parameters:
--
--   ```lean
--   universe uI uX uD uK
--   variable {ι : Type uI}
--   variable [Fintype ι] [DecidableEq ι]
--   variable {D P R Record : Type*} {ι' : Type*} [Fintype ι'] [DecidableEq ι'] [DecidableEq D]
--     [Fintype Record]
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K2_hold_score:102; pullbacks v39; source SHA-256 6ef958f4665bf38b5d47b0b531068fdc57cee8a20b837c0e17f66f223c1413c7']

import Definitions.hex_8a.hex_5a.Def_APFPaper5_K2_HoldScore
import Definitions.hex_b4.hex_01.Def_APFPaper5_K1_identity_exchange_Vocabulary
import Theorems.hex_8e.hex_a8.Thm_APFPaper5_K1_tableForm_markClass
import Theorems.hex_db.hex_1a.Thm_APFPaper5_K1_table_linearizes
import Theorems.hex_59.hex_ea.Thm_APFPaper5_K1_nondegenerate_of_faithful_identity
import Theorems.hex_d7.hex_4c.Thm_APFPaper5_K1_orientationForm_zero_of_symm
import Theorems.hex_77.hex_62.Thm_APFPaper5_K1_ledgerForm_eq_of_symm
import Theorems.hex_2f.hex_c8.Thm_APFPaper5_K1_sourcePartyScore_symm
import Theorems.hex_4f.hex_f3.Thm_APFPaper5_K1_source_counted_family_meets_all_of_K1_with_identity_exchange
import Theorems.hex_b4.hex_78.Thm_APFPaper5_K1_tableForm_symm
import Theorems.hex_86.hex_81.Thm_APFPaper5_K1_roleExchange_respects_null
import Theorems.hex_43.hex_19.Thm_APFPaper5_K1_interchangeable_posDef
import Theorems.hex_e6.hex_5d.Thm_APFPaper5_K1_tableForm_isBilinear
import Theorems.hex_bb.hex_0c.Thm_APFPaper5_K1_interchangeable_marks_satisfy_K1
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Ring
set_option autoImplicit false
universe apfNative_uI

theorem APFPaper5.K2.heldAfter_add :
∀ {ι : Type apfNative_uI} (sigma : ι → ι) (x x' : ι → Real),
  @Eq.{apfNative_uI + 1} (ι → Real)
    (@APFPaper5.K2.heldAfter.{apfNative_uI} ι sigma
      (@HAdd.hAdd.{apfNative_uI, apfNative_uI, apfNative_uI} (ι → Real) (ι → Real) (ι → Real)
        (@instHAdd.{apfNative_uI} (ι → Real)
          (@Pi.instAdd.{apfNative_uI, 0} ι (fun (a : ι) => Real) fun (i : ι) => Real.instAdd))
        x x'))
    (@HAdd.hAdd.{apfNative_uI, apfNative_uI, apfNative_uI} (ι → Real) (ι → Real) (ι → Real)
      (@instHAdd.{apfNative_uI} (ι → Real)
        (@Pi.instAdd.{apfNative_uI, 0} ι (fun (a : ι) => Real) fun (i : ι) => Real.instAdd))
      (@APFPaper5.K2.heldAfter.{apfNative_uI} ι sigma x) (@APFPaper5.K2.heldAfter.{apfNative_uI} ι sigma x')) := by sorry
