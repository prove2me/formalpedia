-- Prove2me | Theorems.hex_8b.hex_f8.Thm_PositivityTheory_ThKF_A_actsD_of
-- name    : PositivityTheory.ThKF.A.actsD_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:00:03.935141+00:00
-- url     : https://prove2.me/theorems/8bf8df7f-833e-53d6-9802-664699d137e5
-- title:
--   A: acts D of
-- statement:
--   The A construction uses the acts D of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ArchimedeanEvaluationVector.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ArchimedeanEvaluationVector.lean#L80-L89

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

theorem PositivityTheory.ThKF.A.actsD_of {S : ℝ → ((κ → AF F) → ℂ) → (κ → AF F) → ℂ} {T : ℝ → (κ → mixedEmbedding.mixedSpace F) → ℂ}
    {f f₁ : SInf F κ} (h0 : f = 0 → f₁ = 0 ∧ ∀ t, S t 0 = 0)
    (h : ∀ t, ∀ g ∈ SB (κ → Af F), S t (pureA F f g) = pureA F (T t) g)
    (hd : ∀ y, HasDerivAt (fun t => T t y) (f₁ y) 0) : ActsD (evI F) S f f₁ := by sorry
