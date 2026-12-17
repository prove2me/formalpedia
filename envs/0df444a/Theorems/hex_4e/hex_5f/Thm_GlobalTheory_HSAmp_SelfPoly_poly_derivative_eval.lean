-- Prove2me | Theorems.hex_4e.hex_5f.Thm_GlobalTheory_HSAmp_SelfPoly_poly_derivative_eval
-- name    : GlobalTheory.HSAmp.SelfPoly.poly_derivative_eval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:58:11.435178+00:00
-- url     : https://prove2.me/theorems/4e5fd06c-9789-58a6-8337-fcc43ae51569
-- title:
--   Self Poly: poly derivative eval
-- statement:
--   The Self Poly construction uses the poly derivative eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionMetricSegmentPolynomial.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionMetricSegmentPolynomial.lean#L50-L62

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_47.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionContinuousLimit
import Definitions.hex_0d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormPowerIntegralHermLineBundlePowStatement
import Definitions.hex_5e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionMetricSegmentPolynomial
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e2.hex_cf.Thm_GlobalTheory_HasTriangularWeight_poly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.SelfPoly
open MvPolynomial

theorem GlobalTheory.HSAmp.SelfPoly.poly_derivative_eval (Θ : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (D : ℕ) (t : ℝ) :
    (poly Θ D).derivative.eval t = ((D : ℝ) + 1) * Θ (X 0 * (C t * X 0 + X 1) ^ D) := by sorry
