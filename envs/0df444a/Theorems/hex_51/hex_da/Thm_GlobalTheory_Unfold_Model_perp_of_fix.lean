-- Prove2me | Theorems.hex_51.hex_da.Thm_GlobalTheory_Unfold_Model_perp_of_fix
-- name    : GlobalTheory.Unfold.Model.perp_of_fix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:53:16.4025+00:00
-- url     : https://prove2.me/theorems/51da0a15-44ff-5bab-8cd0-e2cc3a06ea9a
-- title:
--   Model: perp of fix
-- statement:
--   The Model construction uses the perp of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/UnitriangularLatticeStabiliserSubFrameAutomorphi.lean#L219-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/UnitriangularLatticeStabiliserSubFrameAutomorphi.lean#L219-L229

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
variable {Z : LocDat D} {FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS}

theorem GlobalTheory.Unfold.Model.perp_of_fix {p : PlF D} (f : Fin (D.R.rS + 1) → Vp D p) (g : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p)
    (hu : LocNG.IsUnitary (locH Z p) g) (hf : ∀ a, g (f a) = f a) (x : Vp D p)
    (hx : x ∈ (locH Z p).perp ((locH Z p).X f)) : g x ∈ (locH Z p).perp ((locH Z p).X f) := by sorry
