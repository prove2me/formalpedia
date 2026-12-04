-- Prove2me | Theorems.hex_4e.hex_70.Thm_P2M_GlobalTheory_Unfold_Model_moves_one__1a10b872d3d1
-- name    : P2M_GlobalTheory_Unfold_Model_moves_one__1a10b872d3d1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:50:48.523807+00:00
-- url     : https://prove2.me/theorems/4e700248-2f20-5c07-ab9c-99e8443bd9ac
-- title:
--   P2 M Global Theory Unfold Model moves one  1a10b872d3d1: P2 M Global Theory Unfold Model moves one  1a10b872d3d1
-- statement:
--   The P2 M Global Theory Unfold Model moves one  1a10b872d3d1 construction uses the P2 M Global Theory Unfold Model moves one  1a10b872d3d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/UnitriangularLatticeStabiliserSubFrameAutomorphi.lean#L182-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/UnitriangularLatticeStabiliserSubFrameAutomorphi.lean#L182-L192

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

theorem P2M_GlobalTheory_Unfold_Model_moves_one__1a10b872d3d1 {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] {E : Type} [CommRing E] [Algebra K E]
    [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model K E} {V : Type} [AddCommGroup V] [Module E V]
    {H : Loc.HermSp M V} {r : ℕ} {P : LocNG.FPair H r} (d : LocNG.Datum P) : LocNG.Datum.Moves 1 d d := by sorry

alias «GlobalTheory».«Unfold».«Model».«moves_one'» := P2M_GlobalTheory_Unfold_Model_moves_one__1a10b872d3d1
