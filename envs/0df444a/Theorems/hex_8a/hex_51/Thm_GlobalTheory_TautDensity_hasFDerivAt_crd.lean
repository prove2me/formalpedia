-- Prove2me | Theorems.hex_8a.hex_51.Thm_GlobalTheory_TautDensity_hasFDerivAt_crd
-- name    : GlobalTheory.TautDensity.hasFDerivAt_crd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:10:43.880621+00:00
-- url     : https://prove2.me/theorems/8a5142f8-e80c-52a9-bf9a-87a54cd53783
-- title:
--   Taut Density: has FDeriv At crd
-- statement:
--   The Taut Density construction uses the has FDeriv At crd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMatrixGreenValue.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMatrixGreenValue.lean#L31-L34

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

theorem GlobalTheory.TautDensity.hasFDerivAt_crd (z : ReciprocityTheory.L2DbarEstimates.V 1) :
    HasFDerivAt (fun w : ReciprocityTheory.L2DbarEstimates.V 1 => w 0)
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1) : ReciprocityTheory.L2DbarEstimates.V 1 →L[ℂ] ℂ) z := by sorry
