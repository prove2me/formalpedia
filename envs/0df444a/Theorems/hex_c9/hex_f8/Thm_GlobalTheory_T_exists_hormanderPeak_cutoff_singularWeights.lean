-- Prove2me | Theorems.hex_c9.hex_f8.Thm_GlobalTheory_T_exists_hormanderPeak_cutoff_singularWeights
-- name    : GlobalTheory.T.exists_hormanderPeak_cutoff_singularWeights
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:06:02.187742+00:00
-- url     : https://prove2.me/theorems/c9f856d5-edae-5213-a3ae-2d3aed675b59
-- title:
--   T: exists hormander Peak cutoff singular Weights
-- statement:
--   The T construction uses the exists hormander Peak cutoff singular Weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHormanderPeakCutoffSingularWeightsStatement.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHormanderPeakCutoffSingularWeightsStatement.lean#L28-L29

import Mathlib
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHormanderPeakCutoffSingularWeights
import Mathlib
import Definitions.hex_b0.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BudgetAt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_9b.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsTauZeroNonzeroAll
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_cd.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfL
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_90.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralInvariantChartSetLeMulFundamentalSet
import Definitions.hex_d5.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHormanderPeakCutoffSingularWeightsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.CovHt
open ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_hormanderPeak_cutoff_singularWeights : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (la : ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (x : Frame X.Ψ r), 0 < X.p0 → X.p0 < r → ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x → (∀ τ (a b : Fin r), (b : ℕ) = a + 1 → (b : ℕ) ≠ X.p0 → C1 * ((X.Ψ.card : ℝ) * r) ^ 8 ≤ (la τ a : ℝ) - la τ b) → (∀ τ (a b : Fin r), (a : ℕ) = 0 → (b : ℕ) = r - 1 → C1 * ((X.Ψ.card : ℝ) * r) ^ 8 ≤ (la τ b : ℝ) - la τ a) → (∀ γ ∈ X.Γ, ∀ z z' : ReciprocityTheory.L2DbarEstimates.V (ReciprocityTheory.ChartRestriction.G.AR.Inst.nd X), ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2) → ‖z'‖ ≤ 1 / (100 * (r : ℝ) ^ 2) → ∀ b ∈ Bor X.Ψ r, lact γ (ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X x z) = rmul (ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X x z') b → γ = 1) → ∃ (ρ c : ℝ) (F0 : V (nd X) → ℂ) (ψ : ℕ → Frame X.Ψ r → ℝ) (φ : ℕ → V (nd X) → ℝ) (h : V (nd X) → ℝ≥0∞), 0 < ρ ∧ ρ ≤ 1 / (100 * (r : ℝ) ^ 2) ∧ 0 < c ∧ Metric.closedBall (0 : V (nd X)) ρ ⊆ OmF X x ∧ muF X x (Metric.ball 0 (1 / (100 * (r : ℝ) ^ 2)) ∩ OmF X x) < ⊤ ∧ ContDiffOn ℝ ∞ F0 (OmF X x) ∧ (∀ z, ‖z‖ ≤ ρ / 2 → F0 z = 1) ∧ (∀ z, ρ ≤ ‖z‖ → F0 z = 0) ∧ (∀ z, ‖F0 z‖ ≤ 1) ∧ (∀ k, Measurable (ψ k)) ∧ (∀ k, ∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, ψ k (rmul y b) = ψ k y) ∧ (∀ k, ∀ γ ∈ X.Γ, ∀ y ∈ X.dom, ψ k (lact γ y) = ψ k y) ∧ (∀ k y, ψ k y ≤ 0) ∧ (∀ k, ∀ z ∈ OmF X x, φ k z = phla X la (cpt X x z) - (4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 + 1) * rhF X x z - Real.log (densF X x z) + ψ k (cpt X x z)) ∧ (∀ k, ContDiffOn ℝ ∞ (φ k) (OmF X x)) ∧ (∀ k, ∀ z ∈ OmF X x, ∀ ξ : Fin (nd X) → ℂ, 0 ≤ (leviV (nd X) (fun w => ((φ k w : ℝ) : ℂ)) z ξ).re) ∧ (∀ k, ∀ z ∈ OmF X x, φ (k + 1) z ≤ φ k z) ∧ Measurable h ∧ (∀ k, ∀ z ∈ OmF X x, ∀ ξ : Fin (nd X) → ℂ, ENNReal.ofReal (‖∑ j, wdb (nd X) j F0 z * (starRingEnd ℂ) (ξ j)‖ ^ 2) ≤ h z * ENNReal.ofReal (leviV (nd X) (fun w => ((φ k w : ℝ) : ℂ)) z ξ).re) ∧ (∀ k, ∫⁻ z in OmF X x, h z * ENNReal.ofReal (Real.exp (-φ k z)) ≤ ENNReal.ofReal (Real.exp (C1 * ((∑ τ, ∑ a, |(la τ a : ℝ)|) + ((X.Ψ.card : ℝ) * r) ^ 8))) * muF X x (Metric.ball 0 ρ ∩ OmF X x)) ∧ (∀ z ∈ Metric.ball (0 : V (nd X)) ρ, Real.exp (-phla X la (cpt X x z)) * Real.exp ((4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 + 1) * rhF X x z) ≤ Real.exp (C1 * ((∑ τ, ∑ a, |(la τ a : ℝ)|) + ((X.Ψ.card : ℝ) * r) ^ 8))) ∧ (∀ w ∈ Metric.ball (0 : V (nd X)) (ρ / 2), ENNReal.ofReal (c * ‖w‖ ^ (-(2 * (nd X : ℝ)))) ≤ ⨆ k, ENNReal.ofReal (Real.exp (-ψ k (cpt X x w)))) ∧ (∀ w ∈ Metric.ball (0 : V (nd X)) (ρ / 2), ENNReal.ofReal (c * ‖w‖ ^ (-(2 * (nd X : ℝ)))) ≤ ⨆ k, ENNReal.ofReal (Real.exp (-φ k w))) := by sorry
