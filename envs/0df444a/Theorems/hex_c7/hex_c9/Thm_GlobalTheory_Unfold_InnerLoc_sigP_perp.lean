-- Prove2me | Theorems.hex_c7.hex_c9.Thm_GlobalTheory_Unfold_InnerLoc_sigP_perp
-- name    : GlobalTheory.Unfold.InnerLoc.sigP_perp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:53:14.281979+00:00
-- url     : https://prove2.me/theorems/c7c9d695-7119-5b85-901d-13fd791813de
-- title:
--   Inner Loc: sig P perp
-- statement:
--   The Inner Loc construction uses the sig P perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalInnerLatticeEqOfInnerPreimageEq.lean#L154-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalInnerLatticeEqOfInnerPreimageEq.lean#L154-L167

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.InnerLoc
variable {D : D7}
variable (Z : LocDat D) (p : PlF D)

theorem GlobalTheory.Unfold.InnerLoc.sigP_perp {T : D.host.E} (G : LFlag (VS D) D.R.rS T) {m : ℕ} (l : Fin m → (VS D).V)
    (c : Fin m → Fin D.R.rS → D.host.E) (Fr : LocNG.FrameD (locH Z p) D.R.rS)
    (hf : Fr.f = fun a => frFac Z.δ p a • baseChange₂ D p (frame G a)) (z : Vp D p)
    (hz : z ∈ (locH Z p).perp ((locH Z p).X Fr.f)) : sigP Z p G l c z = 0 := by sorry
