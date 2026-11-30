-- Prove2me | Theorems.hex_6f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_hasSum_integral_finiteIdeleMeasure_of_invariant
-- name    : GroundTheory.Automorphic.GodementSection.hasSum_integral_finiteIdeleMeasure_of_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:24:36.695421+00:00
-- url     : https://prove2.me/theorems/6f8a4ca8-736a-56ae-a319-bc2e748166f8
-- title:
--   Godement Section: has Sum integral finite Idele Measure of invariant
-- statement:
--   The Godement Section construction uses the has Sum integral finite Idele Measure of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionUnramified.lean#L94-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionUnramified.lean#L94-L134

import Mathlib
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GodementSection.hasSum_integral_finiteIdeleMeasure_of_invariant {F : (FiniteAdeleRing (𝓞 K) K)ˣ → ℂ}
    (hFi : Integrable F (finiteIdeleMeasure K))
    (hF : ∀ x, ∀ w ∈ finiteIntegralUnits K, F (x * w) = F x) :
    HasSum (fun c : (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ finiteIntegralUnits K ↦ F c.out)
      (∫ x, F x ∂finiteIdeleMeasure K) := by sorry
