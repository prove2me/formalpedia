-- Prove2me | Theorems.hex_a4.hex_96.Thm_GlobalTheory_CurveDens_det_eq_apply_single
-- name    : GlobalTheory.CurveDens.det_eq_apply_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:14:01.166486+00:00
-- url     : https://prove2.me/theorems/a496cbda-86a3-56d5-97e6-1d6c5a14a71f
-- title:
--   Curve Dens: det eq apply single
-- statement:
--   The Curve Dens construction uses the det eq apply single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarDensityOfTransition.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarDensityOfTransition.lean#L21-L23

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_72.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarDensityOfTransition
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveDens

theorem GlobalTheory.CurveDens.det_eq_apply_single (L : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) :
    L.det = L (EuclideanSpace.single 0 1) 0 := by sorry
