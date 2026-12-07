-- Prove2me | Theorems.hex_90.hex_b4.Thm_GlobalTheory_ThK_Dbl_Bad_norm_eig
-- name    : GlobalTheory.ThK.Dbl.Bad.norm_eig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:36:55.153661+00:00
-- url     : https://prove2.me/theorems/90b4e209-1ccc-5e72-ba35-d2dcc93f91d9
-- title:
--   Bad: norm eig
-- statement:
--   The Bad construction uses the norm eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SchrUnit.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SchrUnit.lean#L32-L42

import Definitions.hex_5c.hex_60.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThetaBox
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_8e.hex_88.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchrUnit
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Bad
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory.ThKG.Loc (idem)
open PositivityTheory.ThKG.Loc.Cone
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThK.Dbl.Bad.norm_eig {G : Type} [Group G] {om : G →* Module.End ℂ ((κ → AF F) → ℂ)} (hu : IsUnitaryOn (adeleClass F) om)
    (hp : ∀ g, ∀ φ ∈ schA F κ, om g φ ∈ schA F κ) {g : G} {Φ} (h : Φ ∈ schA F κ) (h0 : Φ ≠ 0) {c : ℂ} (hc : om g Φ = c • Φ) :
    ‖c‖ = 1 := by sorry
