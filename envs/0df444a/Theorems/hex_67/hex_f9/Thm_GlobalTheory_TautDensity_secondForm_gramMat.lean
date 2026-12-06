-- Prove2me | Theorems.hex_67.hex_f9.Thm_GlobalTheory_TautDensity_secondForm_gramMat
-- name    : GlobalTheory.TautDensity.secondForm_gramMat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:09:32.050544+00:00
-- url     : https://prove2.me/theorems/67f9af1e-9289-5d5b-a0a6-4c9ff82f8d56
-- title:
--   Taut Density: second Form gram Mat
-- statement:
--   The Taut Density construction uses the second Form gram Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMatrixGreenValue.lean#L71-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMatrixGreenValue.lean#L71-L81

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_83.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValue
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.TautDensity

theorem GlobalTheory.TautDensity.secondForm_gramMat (z ξ : ReciprocityTheory.L2DbarEstimates.V 1) :
    secondForm gramMat z ξ = of fun _ _ => ξ 0 := by sorry
