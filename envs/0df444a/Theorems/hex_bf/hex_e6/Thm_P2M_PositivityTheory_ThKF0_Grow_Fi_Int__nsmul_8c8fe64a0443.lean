-- Prove2me | Theorems.hex_bf.hex_e6.Thm_P2M_PositivityTheory_ThKF0_Grow_Fi_Int__nsmul_8c8fe64a0443
-- name    : P2M_PositivityTheory_ThKF0_Grow_Fi_Int__nsmul_8c8fe64a0443
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:47:15.233157+00:00
-- url     : https://prove2.me/theorems/bfe6b3d8-fb12-5aa2-b03e-41740e03c5d9
-- title:
--   P2 M Positivity Theory Th KF0 Grow Fi Int  nsmul 8c8fe64a0443: P2 M Positivity Theory Th KF0 Grow Fi Int  nsmul 8c8fe64a0443
-- statement:
--   The P2 M Positivity Theory Th KF0 Grow Fi Int  nsmul 8c8fe64a0443 construction uses the P2 M Positivity Theory Th KF0 Grow Fi Int  nsmul 8c8fe64a0443 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowFin.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowFin.lean#L17-L20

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

theorem P2M_PositivityTheory_ThKF0_Grow_Fi_Int__nsmul_8c8fe64a0443 {a : Af F} (h : Int' a) (k : ℕ) : Int' (k • a) := by sorry

alias «PositivityTheory».«ThKF0».«Grow».«Fi».«Int'».«nsmul» := P2M_PositivityTheory_ThKF0_Grow_Fi_Int__nsmul_8c8fe64a0443
