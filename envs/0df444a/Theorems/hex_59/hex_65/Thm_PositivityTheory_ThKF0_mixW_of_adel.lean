-- Prove2me | Theorems.hex_59.hex_65.Thm_PositivityTheory_ThKF0_mixW_of_adel
-- name    : PositivityTheory.ThKF0.mixW_of_adel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:40:58.938098+00:00
-- url     : https://prove2.me/theorems/59655e1a-d749-53e4-a9bc-278cc64befc8
-- title:
--   Th KF0: mix W of adel
-- statement:
--   The Th KF0 construction uses the mix W of adel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/MixWOfAdel.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/MixWOfAdel.lean#L53-L60

import Definitions.hex_5a.hex_54.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_LawWLevi
import Definitions.hex_f2.hex_33.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_LevScalar2
import Definitions.hex_6b.hex_b7.Def_Development_WeilBound_ThetaLifts_CTKernel
import Definitions.hex_11.hex_89.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_MixWOfAdel
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)

theorem PositivityTheory.ThKF0.mixW_of_adel (hA : PositivityTheory.Mix.AdelSt) : PositivityTheory.ThKG.MixW := by sorry
