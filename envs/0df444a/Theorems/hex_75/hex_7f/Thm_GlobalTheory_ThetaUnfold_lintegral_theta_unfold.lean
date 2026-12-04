-- Prove2me | Theorems.hex_75.hex_7f.Thm_GlobalTheory_ThetaUnfold_lintegral_theta_unfold
-- name    : GlobalTheory.ThetaUnfold.lintegral_theta_unfold
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:51:14.444375+00:00
-- url     : https://prove2.me/theorems/757f77b7-58e3-5017-ade7-c15f963be0a7
-- title:
--   Theta Unfold: lintegral theta unfold
-- statement:
--   The Theta Unfold construction uses the lintegral theta unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralThetaSeriesUnfoldMirabolic.lean#L74-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralThetaSeriesUnfoldMirabolic.lean#L74-L89

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaSeriesUnfoldMirabolic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CuspRep
open scoped ENNReal Matrix
open GlobalTheory GlobalTheory.ThetaUnfold
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
open NumberField Matrix GlobalTheory.MirTower

theorem GlobalTheory.ThetaUnfold.lintegral_theta_unfold : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (ha : 0 < a) (μ : Measure (GA E a)) [μ.IsHaarMeasure] (𝓕 𝓕P : Set (GA E a)), IsFundamentalDomain (ratGL E a).range 𝓕 μ → IsFundamentalDomain (ratMirU E a (a - 1)) 𝓕P μ → ∀ F : GA E a → (Fin a → Ad E) → ℝ≥0∞, (∀ v : Fin a → E, Measurable fun g : GA E a => F g (Matrix.vecMul (fun i => algebraMap E (Ad E) (v i)) g.val)) → (∀ (γ : GL (Fin a) E) g y, F (ratGL E a γ * g) y = F g y) → ∫⁻ g in 𝓕, ∑' ξ : {v : Fin a → E // v ≠ 0}, F g (Matrix.vecMul (fun i => algebraMap E (Ad E) (ξ.1 i)) g.val) ∂μ = ∫⁻ g in 𝓕P, F g (g.val ⟨a - 1, Nat.sub_lt ha Nat.one_pos⟩) ∂μ := by sorry
