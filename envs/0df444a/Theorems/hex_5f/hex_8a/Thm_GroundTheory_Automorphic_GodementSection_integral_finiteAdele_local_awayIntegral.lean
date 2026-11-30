-- Prove2me | Theorems.hex_5f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteAdele_local_awayIntegral
-- name    : GroundTheory.Automorphic.GodementSection.integral_finiteAdele_local_awayIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:19.75226+00:00
-- url     : https://prove2.me/theorems/5f8ad9d1-47f3-5d9e-9ab3-be46f040bd52
-- title:
--   Godement Section: integral finite Adele local away Integral
-- statement:
--   The Godement Section construction uses the integral finite Adele local away Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L317-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L317-L352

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

theorem GroundTheory.Automorphic.GodementSection.integral_finiteAdele_local_awayIntegral {F : ((v : S) → v.1.adicCompletion K) → ℂ}
    (hF : Integrable F (haarS S)) :
    Integrable (fun x ↦ F (adeleAtS S x) *
      (awayIntegral S : Set (FiniteAdeleRing (𝓞 K) K)).indicator 1 x) (finiteAdeleMeasure K) ∧
      ∫ x, F (adeleAtS S x) * (awayIntegral S : Set (FiniteAdeleRing (𝓞 K) K)).indicator 1 x
          ∂finiteAdeleMeasure K =
        (((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) : ℂ) * ∫ a, F a ∂haarS S := by sorry
