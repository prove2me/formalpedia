-- Prove2me | Theorems.hex_69.hex_8f.Thm_GlobalTheory_T_wachModuleLocalConclusions_usedForms
-- name    : GlobalTheory.T.wachModuleLocalConclusions_usedForms
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:40:14.776386+00:00
-- url     : https://prove2.me/theorems/698f0678-b3f1-5a8d-b38b-34ee6da15c02
-- title:
--   T: wach Module Local Conclusions used Forms
-- statement:
--   The T construction uses the wach Module Local Conclusions used Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleLocalConclusionsUsedFormsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleLocalConclusionsUsedFormsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleLocalConclusionsUsedForms
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleLocalConclusionsUsedFormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.wachModuleLocalConclusions_usedForms : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), DeltaInvariantLattices.UsedLocalConclusion D HW F Cm ∧ DeltaInvariantLattices.ConclusionE D HW F := by sorry
