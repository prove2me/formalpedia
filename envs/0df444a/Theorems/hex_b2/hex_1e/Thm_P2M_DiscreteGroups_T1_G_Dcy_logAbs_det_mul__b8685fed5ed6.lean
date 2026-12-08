-- Prove2me | Theorems.hex_b2.hex_1e.Thm_P2M_DiscreteGroups_T1_G_Dcy_logAbs_det_mul__b8685fed5ed6
-- name    : P2M_DiscreteGroups_T1_G_Dcy_logAbs_det_mul__b8685fed5ed6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T04:06:09.202537+00:00
-- url     : https://prove2.me/theorems/b21e0f38-7754-50fe-859d-827e94ec6ca6
-- title:
--   P2 M Discrete Groups T1 G Dcy log Abs det mul  b8685fed5ed6: P2 M Discrete Groups T1 G Dcy log Abs det mul  b8685fed5ed6
-- statement:
--   The P2 M Discrete Groups T1 G Dcy log Abs det mul  b8685fed5ed6 construction uses the P2 M Discrete Groups T1 G Dcy log Abs det mul  b8685fed5ed6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/SplitCentreMulTor.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/SplitCentreMulTor.lean#L33-L35

import Definitions.hex_cb.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_PowerBoundFastDecay
import Definitions.hex_ca.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ContinuousPA
import Definitions.hex_49.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_SizeBounds_SizetHolds
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_OnlyIsotropic
import Definitions.hex_b7.hex_a2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CuspRapidDecayGL_CuspRapidDecaySiegelGL
import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
import Definitions.hex_17.hex_6b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_SplitCentreMulTor
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.Rs
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GlobalTheory.CuspBoundSiegel
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.Dcy
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_DiscreteGroups_T1_G_Dcy_logAbs_det_mul__b8685fed5ed6 (x y : GA E n) : logAbs (x * y).val.det = logAbs x.val.det + logAbs y.val.det := by sorry

alias «DiscreteGroups».«T1».«G».«Dcy».«logAbs_det_mul'» := P2M_DiscreteGroups_T1_G_Dcy_logAbs_det_mul__b8685fed5ed6
