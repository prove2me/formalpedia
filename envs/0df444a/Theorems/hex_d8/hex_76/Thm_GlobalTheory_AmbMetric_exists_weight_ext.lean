-- Prove2me | Theorems.hex_d8.hex_76.Thm_GlobalTheory_AmbMetric_exists_weight_ext
-- name    : GlobalTheory.AmbMetric.exists_weight_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:34:06.741667+00:00
-- url     : https://prove2.me/theorems/d8767e98-c51d-5f51-8817-07317776b28c
-- title:
--   Amb Metric: exists weight ext
-- statement:
--   The Amb Metric construction uses the exists weight ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/MetricGlue.lean#L309-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/MetricGlue.lean#L309-L370

import Mathlib
import Definitions.hex_18.hex_88.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricLoc
import Definitions.hex_59.hex_1a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricPart
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernIntegralEqDegree
import Definitions.hex_53.hex_97.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricConj
import Definitions.hex_83.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricGlue
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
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
open GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open scoped ContDiff
open GlobalTheory GlobalTheory.AmbMetric
variable {k : Type} [CommRing k]
variable {P X : Scheme.{0}} {q : P ⟶ Sp k} {p : X ⟶ Sp k}

theorem GlobalTheory.AmbMetric.exists_weight_ext (i : X ⟶ P) [IsClosedImmersion i] (hi : i ≫ q = p) {N : ℕ} (hP : IsArithVar q N)
    (hs : GenSmooth q N) (B : LB P) (hB : B.IsLB) (χ : ∀ σ : k →+* ℂ, Weight p σ (B.pull i))
    (hχ : ∀ σ, (χ σ).IsCInf) (hχc : ∀ σ σ', (χ σ).IsConj (χ σ')) :
    ∃ ψ : ∀ σ : k →+* ℂ, Weight q σ B, (∀ σ, (ψ σ).IsCInf) ∧ (∀ σ σ', (ψ σ).IsConj (ψ σ')) ∧
      ∀ (σ : k →+* ℂ) (c : B.ι) (x : CxPts p σ), PtsOver.map i hi (spMap σ) x ∈ ptsIn q σ (B.U c) →
        (ψ σ).φ c (PtsOver.map i hi (spMap σ) x) = (χ σ).φ (fun _ => c) x := by sorry
