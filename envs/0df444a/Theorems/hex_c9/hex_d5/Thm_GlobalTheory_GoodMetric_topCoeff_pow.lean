-- Prove2me | Theorems.hex_c9.hex_d5.Thm_GlobalTheory_GoodMetric_topCoeff_pow
-- name    : GlobalTheory.GoodMetric.topCoeff_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:09:45.942521+00:00
-- url     : https://prove2.me/theorems/c9d5e003-8091-58eb-9e4e-d02a862ae526
-- title:
--   Good Metric: top Coeff pow
-- statement:
--   The Good Metric construction uses the top Coeff pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AntisymmFibrePointTwo.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AntisymmFibrePointTwo.lean#L16-L37

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.GoodMetric

theorem GlobalTheory.GoodMetric.topCoeff_pow {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    topCoeff ((∑ a, ∑ b, C (K a b) * X (a, b)) ^ n) = n.factorial * K.det := by sorry
