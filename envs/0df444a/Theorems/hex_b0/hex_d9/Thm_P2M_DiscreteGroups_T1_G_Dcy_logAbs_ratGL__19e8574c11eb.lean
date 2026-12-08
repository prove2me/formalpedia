-- Prove2me | Theorems.hex_b0.hex_d9.Thm_P2M_DiscreteGroups_T1_G_Dcy_logAbs_ratGL__19e8574c11eb
-- name    : P2M_DiscreteGroups_T1_G_Dcy_logAbs_ratGL__19e8574c11eb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T04:06:24.687713+00:00
-- url     : https://prove2.me/theorems/b0d91f43-edb5-52e9-a56f-1438f5984af3
-- title:
--   P2 M Discrete Groups T1 G Dcy log Abs rat GL  19e8574c11eb: P2 M Discrete Groups T1 G Dcy log Abs rat GL  19e8574c11eb
-- statement:
--   The P2 M Discrete Groups T1 G Dcy log Abs rat GL  19e8574c11eb construction uses the P2 M Discrete Groups T1 G Dcy log Abs rat GL  19e8574c11eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/SplitCentreMulTor.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/SplitCentreMulTor.lean#L37-L41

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

theorem P2M_DiscreteGroups_T1_G_Dcy_logAbs_ratGL__19e8574c11eb (γ : GL (Fin n) E) : logAbs (ratGL E n γ).val.det = 0 := by sorry

alias «DiscreteGroups».«T1».«G».«Dcy».«logAbs_ratGL'» := P2M_DiscreteGroups_T1_G_Dcy_logAbs_ratGL__19e8574c11eb
