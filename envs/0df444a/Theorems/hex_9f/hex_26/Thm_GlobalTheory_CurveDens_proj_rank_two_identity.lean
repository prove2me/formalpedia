-- Prove2me | Theorems.hex_9f.hex_26.Thm_GlobalTheory_CurveDens_proj_rank_two_identity
-- name    : GlobalTheory.CurveDens.proj_rank_two_identity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:11:10.661653+00:00
-- url     : https://prove2.me/theorems/9f269f95-fa3f-5695-b27d-3ac445553a21
-- title:
--   Curve Dens: proj rank two identity
-- statement:
--   The Curve Dens construction uses the proj rank two identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormDbarFormSubLogMetricLe.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormDbarFormSubLogMetricLe.lean#L13-L40

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_da.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDbarFormSubLogMetricLe
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq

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
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open Matrix Complex ComplexConjugate
open GlobalTheory GlobalTheory.CurveDens

theorem GlobalTheory.CurveDens.proj_rank_two_identity (A Dr : ℝ) (C x y da q : ℂ) (hA : 0 < A) (hQpos : 0 < Dr - normSq C / A) :
    ‖(x * da + y * (A*q + da*((A:ℂ)⁻¹*C))) - (x * A + y * C) * (((A⁻¹:ℝ):ℂ) * da)‖^2 =
    (A * (x * A * conj x + x * conj C * conj y + y * C * conj x + y * Dr * conj y).re - ‖x*A + y*C‖^2) *
      (Real.pi * (2 * (-I * (kappa * ((((Dr - normSq C / A : ℝ)) : ℂ)⁻¹ * conj (-q) * A * (-q)))).re)) := by sorry
