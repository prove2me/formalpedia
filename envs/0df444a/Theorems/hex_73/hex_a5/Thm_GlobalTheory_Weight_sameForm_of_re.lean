-- Prove2me | Theorems.hex_73.hex_a5.Thm_GlobalTheory_Weight_sameForm_of_re
-- name    : GlobalTheory.Weight.sameForm_of_re
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:56:33.153595+00:00
-- url     : https://prove2.me/theorems/73a57bf2-caa5-5fd1-b4e5-0a26f6e92486
-- title:
--   Weight: same Form of re
-- statement:
--   The Weight construction uses the same Form of re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AnalyticOnNhdFinChartIff.lean#L476-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AnalyticOnNhdFinChartIff.lean#L476-L484

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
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
open ReciprocityTheory.L2DbarEstimates (V leviV)
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff
open GlobalTheory
open CxPts
open FinChart
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
open GlobalTheory.Weight
open AnRead
variable {R : AnRead p σ D} {A : FinHolAtlas D (CxPts p σ)} {B B' : LB Y}
variable {φ : Weight p σ B}
variable (φ)

theorem GlobalTheory.Weight.sameForm_of_re (hA : IsAlgAtlas A) {Q : LocPot (CxPts p σ)} (hQ : IsPotential A Q)
    (h : ∀ x, ∃ i, x ∈ ptsIn p σ (B.U i) ∧ ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ G : CxPts p σ → ℂ,
      R.HoloOn W G ∧ ∀ z ∈ W, φ.φ i z / 2 = Q.φ x z + (G z).re) : SameForm A φ.locPot Q := by sorry
