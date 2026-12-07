-- Prove2me | Theorems.hex_d7.hex_b5.Thm_PositivityTheory_ThKF_A_acts_of
-- name    : PositivityTheory.ThKF.A.acts_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:21:16.476862+00:00
-- url     : https://prove2.me/theorems/d7b5903e-3e06-5334-97e8-7a05afdc6eb2
-- title:
--   A: acts of
-- statement:
--   The A construction uses the acts of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ArchimedeanEvaluationVector.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ArchimedeanEvaluationVector.lean#L73-L78

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_7b.hex_85.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_NonemptyCoord
import Definitions.hex_7d.hex_e9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanEvaluationVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.A
open scoped TensorProduct NNReal ENNReal Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Real RealInnerProductSpace Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKF.W GlobalTheory.HeisSchA GlobalTheory.RealWeil
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKF.A.acts_of {S : Module.End ℂ ((κ → AF F) → ℂ)} {T : SInf F κ →ₗ[ℂ] SInf F κ}
    (h : ∀ f : SInf F κ, ∀ g ∈ SB (κ → Af F), S (pureA F f g) = pureA F (T f) g) (f : SInf F κ) :
    Acts (evI F) S f (T f) := by sorry
