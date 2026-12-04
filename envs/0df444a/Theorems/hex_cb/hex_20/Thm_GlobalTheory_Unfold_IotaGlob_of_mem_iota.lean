-- Prove2me | Theorems.hex_cb.hex_20.Thm_GlobalTheory_Unfold_IotaGlob_of_mem_iota
-- name    : GlobalTheory.Unfold.IotaGlob.of_mem_iota
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:59:16.468846+00:00
-- url     : https://prove2.me/theorems/cb20a1b4-e1e7-5796-ac73-3f613273a7a3
-- title:
--   Iota Glob: of mem iota
-- statement:
--   The Iota Glob construction uses the of mem iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalGraphEqOfLocalIotaAgree.lean#L202-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalGraphEqOfLocalIotaAgree.lean#L202-L216

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_98.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalGraphEqOfLocalIotaAgree
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.IotaGlob
variable {D : D7}

theorem GlobalTheory.Unfold.IotaGlob.of_mem_iota (Z : LocDat D) (p : PlF D) (g : Loc.SplitG (Z.M p).L) (L : Submodule (Z.M p).L.O (Vp D p))
    (f f' : Fin (D.R.rS + 1) → Vp D p) (T T' : (D.s.atP p).Fp)
    (x' : (locH Z p).perp ((locH Z p).X f')) (x : (locH Z p).perp ((locH Z p).X f))
    (h : ((locH Z p).mkW f' x', (locH Z p).mkW f x) ∈ (locH Z p).iotaGraph g ⟨L, f, f', T, T'⟩) :
    ∃ y' : (locH Z p).perp ((locH Z p).X f'), ∃ y : (locH Z p).perp ((locH Z p).X f),
      (y' : Vp D p) ∈ L ∧ (y : Vp D p) ∈ L ∧
      (y : Vp D p) - y' ∈ (locH Z p).smulLat (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp)) L ∧
      (x' : Vp D p) - y' ∈ (locH Z p).X f' ∧ (x : Vp D p) - y ∈ (locH Z p).X f := by sorry
