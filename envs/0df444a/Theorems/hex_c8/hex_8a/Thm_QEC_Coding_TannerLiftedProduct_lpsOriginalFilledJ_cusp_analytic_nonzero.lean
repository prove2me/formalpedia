-- Prove2me | Theorems.hex_c8.hex_8a.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalFilledJ_cusp_analytic_nonzero
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalFilledJ_cusp_analytic_nonzero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T23:16:29.258551+00:00
-- url     : https://prove2.me/theorems/c88ad567-7dc5-4775-94b2-9d7b3230f400
-- title:
--   Tanner Lifted Product: lps Original Filled J cusp analytic nonzero
-- statement:
--   Analyticity at every nonzero point of every true cusp-chart target, proved by actual analytic overlap with an interior chart; used by all-chart meromorphy.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalModularFunction.lean#L330-L358
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalModularFunction.lean#L330-L358

import Definitions.hex_74.hex_69.Def_QEC_Coding_ExpanderCodes_LPSOriginalFilledConnected
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Analysis.Meromorphic.Order
import Definitions.hex_8e.hex_42.Def_QEC_Coding_ExpanderCodes_LPSOriginalModularFunction
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalFilledJ_cusp_analytic_nonzero (N : ℕ) [NeZero N] (hN : 4∣N)
    (c : CuspOrbits (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)))
    (z : ℂ) (hz : z∈(lpsOriginalFilledCuspPartialEquiv N (lpsOriginalCuspRepresentative N c)).target)
    (hz0 : z≠0) :
    letI := lpsOriginalFilledTopology N
    AnalyticAt ℂ (fun w : ℂ => lpsOriginalFilledJ N
      ((lpsOriginalFilledCuspChart N c).symm w)) z := by sorry
