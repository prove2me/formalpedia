-- Prove2me | Theorems.hex_7a.hex_f5.Thm_GlobalTheory_CurveDens_integrableOn_and_sub_withDensity
-- name    : GlobalTheory.CurveDens.integrableOn_and_sub_withDensity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:24:56.408696+00:00
-- url     : https://prove2.me/theorems/7af55ebb-99ca-52dd-8317-3449cbd64ea3
-- title:
--   Curve Dens: integrable On and sub with Density
-- statement:
--   The Curve Dens construction uses the integrable On and sub with Density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensityInequalityLogOneSubCosSq.lean#L21-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensityInequalityLogOneSubCosSq.lean#L21-L50

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMeasureDensityExistsStatement
import Definitions.hex_14.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityInequalityLogOneSubCosSq
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurveDens
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y}

theorem GlobalTheory.CurveDens.integrableOn_and_sub_withDensity {g F : Y → ℝ} {S : Set Y} (hg : Measurable g)
    (hS : MeasurableSet S)
    (h₁ : IntegrableOn F S (ν.withDensity fun y => ENNReal.ofReal (g y)))
    (h₂ : IntegrableOn F S (ν.withDensity fun y => ENNReal.ofReal (-g y))) :
    IntegrableOn (fun y => g y * F y) S ν ∧
      (∫ y in S, F y ∂(ν.withDensity fun y => ENNReal.ofReal (g y))) -
        (∫ y in S, F y ∂(ν.withDensity fun y => ENNReal.ofReal (-g y))) =
      ∫ y in S, g y * F y ∂ν := by sorry
