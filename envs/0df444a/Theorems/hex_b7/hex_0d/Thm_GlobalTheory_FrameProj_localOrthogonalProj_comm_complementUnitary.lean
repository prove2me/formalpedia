-- Prove2me | Theorems.hex_b7.hex_0d.Thm_GlobalTheory_FrameProj_localOrthogonalProj_comm_complementUnitary
-- name    : GlobalTheory.FrameProj.localOrthogonalProj_comm_complementUnitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:04:22.379082+00:00
-- url     : https://prove2.me/theorems/b70d4a30-a048-5ca6-88ab-5a0cd59e1dcc
-- title:
--   Frame Proj: local Orthogonal Proj comm complement Unitary
-- statement:
--   The Frame Proj construction uses the local Orthogonal Proj comm complement Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalOrthogonalProjCommComplementUnitary.lean#L206-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalOrthogonalProjCommComplementUnitary.lean#L206-L258

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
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
open GlobalTheory GlobalTheory.FrameProj
variable {D : D7} (Z : LocDat D) (p : PlF D)

theorem GlobalTheory.FrameProj.localOrthogonalProj_comm_complementUnitary {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
    (FP : LocNG.FPair (locH Z p) D.R.rS)
    (hA : FP.A.f = fun a => frFac Z.δ p a • baseChange₂ D p (frame F a))
    (hB : FP.B.f = fun a => frFac Z.δ p a • baseChange₂ D p (frame F' a))
    (g : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p) (hg : g ∈ FP.UW0) (y : Vp D p) :
    projP Z p (Xplus F ⊔ Xplus F') (g y) = g (projP Z p (Xplus F ⊔ Xplus F') y) := by sorry
