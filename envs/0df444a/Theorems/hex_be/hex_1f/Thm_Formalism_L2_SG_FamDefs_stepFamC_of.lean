-- Prove2me | Theorems.hex_be.hex_1f.Thm_Formalism_L2_SG_FamDefs_stepFamC_of
-- name    : Formalism.L2.SG.FamDefs.stepFamC_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:04:55.593159+00:00
-- url     : https://prove2.me/theorems/be1f63e3-02e3-5259-a721-58dcbeff4fb9
-- title:
--   Fam Defs: step Fam C of
-- statement:
--   The Fam Defs construction uses the step Fam C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FamDefs.lean#L324-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FamDefs.lean#L324-L358

import Mathlib
import Definitions.hex_c5.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FamDefs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}

theorem Formalism.L2.SG.FamDefs.stepFamC_of (hG6 : ∀ D : D7, 4 * D.R.rS + 7 ≤ D.R.k → LocalLowerBoundAllCosets D.R.k D.R.rS 9) (hH : HTie) (hG5 : OrbitFamilyIdentityNonGeneric)
    (hW : WeightsNG) (hG4 : ProductStructureNonGeneric) (hE : ExistNG) : StepFamC := by sorry
