-- Prove2me | Theorems.hex_be.hex_78.Thm_GlobalTheory_ThK_Dbl_Dense_lintegral_eq
-- name    : GlobalTheory.ThK.Dbl.Dense.lintegral_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:41:00.533074+00:00
-- url     : https://prove2.me/theorems/be789221-d585-5e47-bb40-e1b8ac0ac253
-- title:
--   Dense: lintegral eq
-- statement:
--   The Dense construction uses the lintegral eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RealInvL.lean#L428-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RealInvL.lean#L428-L480

import Mathlib
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_c0.hex_36.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RealInvL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal ENNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {κ : Type} [Fintype κ]
variable {F : Type} [Field F] [NumberField F]
variable (F) (κ : Type)
variable {F κ} [Fintype κ]
open scoped Classical

theorem GlobalTheory.ThK.Dbl.Dense.lintegral_eq {S : ((κ → AF F) → ℂ) → (κ → AF F) → ℂ}
    (hU : ∀ μ : @Measure (κ → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
      ∀ φ ∈ schA F κ, ∫⁻ x, ‖S φ x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂μ) {f f' : SInf F κ}
    (h : ∀ g ∈ SB (κ → Af F), S (pureA F f g) = pureA F f' g) : ∫⁻ x, ‖f' x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by sorry
