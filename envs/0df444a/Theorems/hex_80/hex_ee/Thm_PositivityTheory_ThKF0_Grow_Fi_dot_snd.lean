-- Prove2me | Theorems.hex_80.hex_ee.Thm_PositivityTheory_ThKF0_Grow_Fi_dot_snd
-- name    : PositivityTheory.ThKF0.Grow.Fi.dot_snd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:55:59.312151+00:00
-- url     : https://prove2.me/theorems/80eeb4cb-cf1a-5efa-981c-b13beb10f08d
-- title:
--   Fi: dot snd
-- statement:
--   The Fi construction uses the dot snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowFin.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowFin.lean#L80-L81

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_03.hex_45.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Fi
open scoped Matrix NNReal ENNReal Classical Pointwise
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKF0.Grow.Fi.dot_snd (x y : κ → AF F) : (x ⬝ᵥ y).2 = (fun i => (x i).2) ⬝ᵥ fun i => (y i).2 := by sorry
