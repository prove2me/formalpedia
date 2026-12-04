-- Prove2me | Theorems.hex_d0.hex_92.Thm_GlobalTheory_WeightFamily_Reading_Isometric_topDens_eq
-- name    : GlobalTheory.WeightFamily.Reading.Isometric.topDens_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:39:22.376758+00:00
-- url     : https://prove2.me/theorems/d0922fb6-0f81-517d-bbaa-25b64e1caedf
-- title:
--   Isometric: top Dens eq
-- statement:
--   The Isometric construction uses the top Dens eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SecondCountableTopologyOfIsProjOver.lean#L814-L826
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SecondCountableTopologyOfIsProjOver.lean#L814-L826

import Mathlib
import Definitions.hex_83.hex_ba.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_LintegralBallRpowLtTop
import Definitions.hex_67.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_APrimeI
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NoCommonZeroCombVal
import Definitions.hex_13.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOnEqZeroOfEqOne
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff TensorProduct
open MeasureTheory ReciprocityTheory.L2DbarEstimates.Y
open scoped ENNReal
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open CxPts
variable {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
open GlobalTheory.WeightFamily
open AnRead
variable [SmoothOfRelativeDimension D p] {R : AnRead p σ D} {κ : Type} (F : WeightFamily R κ)
variable [Fintype κ]
variable {F} {c c' : F.Idx} {y : CxPts p σ}
variable (F)
variable [DecidableEq κ] [T2Space (CxPts p σ)] [SecondCountableTopology (CxPts p σ)]
open GlobalTheory.WeightFamily.Reading
variable {F} {A B : LB Y} {m m' : Option κ → ℤ} (r : F.Reading B m) {s t : B.ι → CxPts p σ → ℂ}
variable {r}

theorem GlobalTheory.WeightFamily.Reading.Isometric.topDens_eq {φ : Weight p σ B} (h : r.Isometric φ) (K : CanonLB p D)
    {f : (CechPic.tens K.bundle B).ι → CxPts p σ → ℂ} (hf : f ∈ R.holSec (CechPic.tens K.bundle B))
    (hy : y ∈ (F.atlas.chart c).source) : (F.refine.chart c).topDens K φ f y =
      2 ^ D * (F.atlas.nsq (F.atlas.kap + m) (((canon F K).tens r).read f) y *
        Real.exp (F.atlas.ph F.atlas.kap c y)) := by sorry
