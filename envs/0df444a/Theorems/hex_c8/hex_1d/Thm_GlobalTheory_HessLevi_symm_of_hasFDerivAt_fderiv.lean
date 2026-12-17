-- Prove2me | Theorems.hex_c8.hex_1d.Thm_GlobalTheory_HessLevi_symm_of_hasFDerivAt_fderiv
-- name    : GlobalTheory.HessLevi.symm_of_hasFDerivAt_fderiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:26:20.819678+00:00
-- url     : https://prove2.me/theorems/c81d4b3a-72ca-5c1c-bb6a-81805c2711f4
-- title:
--   Hess Levi: symm of has FDeriv At fderiv
-- statement:
--   The Hess Levi construction uses the symm of has FDeriv At fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HessianEqOfLeviFormEq.lean#L11-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HessianEqOfLeviFormEq.lean#L11-L117

import Mathlib
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_4a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianEqOfLeviFormEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ChernWeilLine
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Classical
open GlobalTheory GlobalTheory.HessLevi
open Filter Topology Metric

theorem GlobalTheory.HessLevi.symm_of_hasFDerivAt_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {z : E} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : HasFDerivAt (fderiv ℝ φ) H z) (u v : E) : H u v = H v u := by sorry
