-- Prove2me | Theorems.hex_cf.hex_0c.Thm_PositivityTheory_Mix_adelSt_of
-- name    : PositivityTheory.Mix.adelSt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:03:49.758575+00:00
-- url     : https://prove2.me/theorems/cf0cc016-4f65-557c-8b6e-0838b293e162
-- title:
--   Mix: adel St of
-- statement:
--   The Mix construction uses the adel St of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MCGlue.lean#L97-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MCGlue.lean#L97-L124

import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PureSt
import Definitions.hex_4d.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_IndicatorMem
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_62.hex_3e.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictMod
import Definitions.hex_f8.hex_3f.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MCGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Mix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.KCo
  GlobalTheory.CompanionTheory.Ar.RT.Move
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "pureT" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure

theorem PositivityTheory.Mix.adelSt_of (hP : PureSt) (hF : FinSt) (hI : InfSt) : AdelSt := by sorry
