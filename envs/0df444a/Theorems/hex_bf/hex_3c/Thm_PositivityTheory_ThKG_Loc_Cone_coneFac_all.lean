-- Prove2me | Theorems.hex_bf.hex_3c.Thm_PositivityTheory_ThKG_Loc_Cone_coneFac_all
-- name    : PositivityTheory.ThKG.Loc.Cone.coneFac_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:38:06.218635+00:00
-- url     : https://prove2.me/theorems/bf3c6678-2462-548e-a4fc-6c6fe962407e
-- title:
--   Cone: cone Fac all
-- statement:
--   The Cone construction uses the cone Fac all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/VacShiftOf.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/VacShiftOf.lean#L27-L32

import Definitions.hex_34.hex_c4.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ConeFactorisationOfCodimensionTwo
import Definitions.hex_1e.hex_05.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_KAtCompact
import Definitions.hex_61.hex_cb.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FinSpan
import Definitions.hex_4a.hex_26.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealId0
import Definitions.hex_b7.hex_f0.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubMain
import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Definitions.hex_37.hex_10.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_VacShiftOf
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF

theorem PositivityTheory.ThKG.Loc.Cone.coneFac_all (hA : ActsEx) (hSt : StabEx) (hO : ArchOp) (hU : ArchUniq) (hPS : PositivityTheory.Mix.PureSt) (hAr : ArchCone) (v : VacFixX) :
    PositivityTheory.ThKEnd.Comp.ConeIntegralFactorisation ∧ ConeFacA ∧ ConeFacB := by sorry
