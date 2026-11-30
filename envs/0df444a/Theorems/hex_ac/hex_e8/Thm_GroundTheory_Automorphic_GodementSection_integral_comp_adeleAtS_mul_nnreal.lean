-- Prove2me | Theorems.hex_ac.hex_e8.Thm_GroundTheory_Automorphic_GodementSection_integral_comp_adeleAtS_mul_nnreal
-- name    : GroundTheory.Automorphic.GodementSection.integral_comp_adeleAtS_mul_nnreal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:25:47.241+00:00
-- url     : https://prove2.me/theorems/ace8f0ef-41a0-44be-8b46-b1deb8bfdfd1
-- title:
--   Godement Section: integral comp adele At S mul nnreal
-- statement:
--   The Godement Section construction uses the integral comp adele At S mul nnreal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L169-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L169-L214

import Mathlib
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open NumberField IsDedekindDomain MeasureTheory Filter Topology GroundTheory.Global GroundTheory.LocalField
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise ValuativeRel
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {S : Finset (HeightOneSpectrum (𝓞 K))}

theorem GroundTheory.Automorphic.GodementSection.integral_comp_adeleAtS_mul_nnreal {g : FiniteAdeleRing (𝓞 K) K → ℝ≥0}
    (hg : Measurable g) (hinv : ∀ a x, g (adeleSingleS S a + x) = g x)
    (hgi : Integrable ((adeleAtS S ⁻¹' intS S).indicator fun x ↦ (g x : ℝ)) (finiteAdeleMeasure K))
    {F : ((v : S) → v.1.adicCompletion K) → ℂ} (hF : Integrable F (haarS S)) :
    Integrable (fun x ↦ F (adeleAtS S x) * ((g x : ℝ) : ℂ)) (finiteAdeleMeasure K) ∧
      ∫ x, F (adeleAtS S x) * ((g x : ℝ) : ℂ) ∂finiteAdeleMeasure K =
        (∫ a, F a ∂haarS S) *
          ((∫ x, (adeleAtS S ⁻¹' intS S).indicator (fun x ↦ (g x : ℝ)) x
            ∂finiteAdeleMeasure K : ℝ) : ℂ) := by sorry
