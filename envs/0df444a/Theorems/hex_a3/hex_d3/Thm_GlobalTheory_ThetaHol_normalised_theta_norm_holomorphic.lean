-- Prove2me | Theorems.hex_a3.hex_d3.Thm_GlobalTheory_ThetaHol_normalised_theta_norm_holomorphic
-- name    : GlobalTheory.ThetaHol.normalised_theta_norm_holomorphic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:06:39.169323+00:00
-- url     : https://prove2.me/theorems/a3d33108-f348-5fd7-ac3c-38d19ef74374
-- title:
--   Theta Hol: normalised theta norm holomorphic
-- statement:
--   The Theta Hol construction uses the normalised theta norm holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PointwiseNormCanonicalThetaEqSqThetaConstant.lean#L492-L522
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PointwiseNormCanonicalThetaEqSqThetaConstant.lean#L492-L522

import Mathlib
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_58.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormalisedThetaNormInvariant
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PeriodTorusConstantEqBase
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UnimodularSymplecticCoordinatesAndLatticeRank
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_ff.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormCanonicalThetaEqSqThetaConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.ThetaHol
open Matrix Complex MeasureTheory
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open GlobalTheory.ThFr GlobalTheory.CanTh
noncomputable section

theorem GlobalTheory.ThetaHol.normalised_theta_norm_holomorphic : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : DataX E r), (∃ w0 : 𝓞 E, ∀ u ∈ X.Λ, ∀ v ∈ X.Λ, ∃ k : ℤ, Algebra.trace ℚ E (X.ξ0 * herm X.Gm u (((w0 : E) - cc (w0 : E)) • v)) - Algebra.trace ℚ E (X.ξ0 * herm X.Gm u v) = 2 * k) → ∃ (Θ : (Fin r → E) → Frame X.Ψ r → ℂ) (D : Frame X.Ψ r → ℂ) (κ : ℝ), 0 < κ ∧ (∀ v, DifferentiableOn ℂ (Θ v) X.dom) ∧ DifferentiableOn ℂ D X.dom ∧ (∀ x ∈ X.dom, D x ≠ 0) ∧ ∀ x ∈ X.dom, ∀ (A : TorusAt X.toData x) (v : Fin r → E), A.T.ptN2 1 A.s (fun _ => A.φ v) / A.T.l2 1 A.s = κ * ‖Θ v x‖ ^ 2 * ‖D x‖ * X.nfac (fun _ j => if X.p0 ≤ (j : ℕ) then 1 else -1) x := by sorry
