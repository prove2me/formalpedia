-- Prove2me | Theorems.hex_6c.hex_2d.Thm_GlobalTheory_ChernMA_locDens_eq
-- name    : GlobalTheory.ChernMA.locDens_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:50:04.791401+00:00
-- url     : https://prove2.me/theorems/6c2dacf8-70f9-56d5-b19c-30fc0feba756
-- title:
--   Chern MA: loc Dens eq
-- statement:
--   The Chern MA construction uses the loc Dens eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictChernPart.lean#L76-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictChernPart.lean#L76-L89

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_f1.hex_f5.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Measure
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictChernPart
import Theorems.hex_53.hex_c0.Thm_GlobalTheory_SameForm_locDens_eq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V cHess bas wd wdb)
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CxPts GlobalTheory.FinChart
open scoped ENNReal
open GlobalTheory GlobalTheory.ChernMA
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
  {B : LB Y} {φ : Weight p σ B} {A : FinHolAtlas D (CxPts p σ)}

theorem GlobalTheory.ChernMA.locDens_eq (h : φ.IsCInf) {c : AlgChart p σ D} {j : Fin A.n} (hc : A.chart j = c.finChart)
    {z : Fin D → ℂ} (hz : z ∈ c.finChart.target) :
    locDens A (fun _ => φ.locPot) j z = c.chernDens φ (c.finChart.symm z) := by sorry
