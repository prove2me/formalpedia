-- Prove2me | Theorems.hex_ad.hex_d3.Thm_GlobalTheory_ColClassNumber_classNumber_all
-- name    : GlobalTheory.ColClassNumber.classNumber_all
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:19:46.198825+00:00
-- url     : https://prove2.me/theorems/add30f23-0a4d-59e8-a298-65786eab1ee1
-- title:
--   Col Class Number: class Number all
-- statement:
--   The Col Class Number construction uses the class Number all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassNumberAll.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassNumberAll.lean#L11-L12

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_dd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MassSelfDualLatticeFirstSpaceEq
import Definitions.hex_4a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeOverColumnBaseLatticeStatement
import Definitions.hex_3a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabiliserSelfDualLatticeLevelIndexFormulaStatement
import Definitions.hex_26.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassNumberAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ColClassNumber
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice

theorem GlobalTheory.ColClassNumber.classNumber_all (D : D7) (Lv : LevelData D) : ClassNumberFormula₂ D Lv := by sorry
