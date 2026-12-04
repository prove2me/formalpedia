-- Prove2me | Theorems.hex_5b.hex_66.Thm_GlobalTheory_Unfold_Model_gdat_congr
-- name    : GlobalTheory.Unfold.Model.gdat_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:54:50.482254+00:00
-- url     : https://prove2.me/theorems/5b66b1bd-fd2e-5751-ab48-5b56f73539b2
-- title:
--   Model: gdat congr
-- statement:
--   The Model construction uses the gdat congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/UnitriangularLatticeStabiliserSubFrameAutomorphi.lean#L158-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/UnitriangularLatticeStabiliserSubFrameAutomorphi.lean#L158-L160

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')

theorem GlobalTheory.Unfold.Model.gdat_congr {h : GV D} (hh : h ∈ H0 F F') {Λ₁ Λ₂ : LV D} (e : gdat F F' Λ₁ = gdat F F' Λ₂) :
    gdat F F' (Formalism.HermitianLatticesTheory.gmap h Λ₁) = gdat F F' (Formalism.HermitianLatticesTheory.gmap h Λ₂) := by sorry
