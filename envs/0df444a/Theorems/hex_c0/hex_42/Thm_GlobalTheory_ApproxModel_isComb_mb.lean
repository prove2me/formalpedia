-- Prove2me | Theorems.hex_c0.hex_42.Thm_GlobalTheory_ApproxModel_isComb_mb
-- name    : GlobalTheory.ApproxModel.isComb_mb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:40:08.644503+00:00
-- url     : https://prove2.me/theorems/c042b384-589e-575b-a546-e6d743701ba4
-- title:
--   Approx Model: is Comb mb
-- statement:
--   The Approx Model construction uses the is Comb mb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbIsModel.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbIsModel.lean#L23-L33

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfCurveDegreesNonneg
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedAdelicMetricIdentityStatement
import Definitions.hex_ad.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedOfPositiveNorms
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelForRootMetricsStatement
import Definitions.hex_71.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMetricConjugationInvariantStatement
import Definitions.hex_54.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConjugateInvariantWeightStatement
import Definitions.hex_cc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightConjugationCompatibilityStatement
import Definitions.hex_f2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbIsModel
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.TrueGeo
open scoped ENNReal Classical
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ApproxModel

theorem GlobalTheory.ApproxModel.isComb_mb {D : D7} (O : Setup D) (hC : O.Core) {A : SlopeTestRemainingChoices O.Y} {T : Real0 O.Y} {H : Ht O.Y}
    (hR : O.Reads A T H) {B : ℝ} (hB : 2 ≤ B) {u : Mean4.Wt O.Y} {s : ℚ} (hu : IsRat O.Y u) (hs : 0 < s)
    (hd : WeightThresholdDefs.Dominant O.Y (A.sh u s)) (c : O.s.Comp) :
    IsComb (O.Mb B u s c) (fun o : Option (DV.Rt D.what₂.Tau O.N) => o.elim (O.met.ab c) (O.root0 c (FlagAr.setB O.Y B)))
      (fun o : Option (DV.Rt D.what₂.Tau O.N) => o.elim (s : ℝ) fun x => -(u x.1 x.2 - s * O.met.dir x.1 x.2))
      (fun σ z => O.met.reg c σ (fun τ i => u τ i - s * O.met.dir τ i) (Real.exp (-((s : ℝ) ^ 2)⁻¹)) z / 2) := by sorry
