-- Prove2me | Theorems.hex_9e.hex_5e.Thm_GroundTheory_Automorphic_GodementSection_isFiniteMeasureOnCompacts_addAwayImageS
-- name    : GroundTheory.Automorphic.GodementSection.isFiniteMeasureOnCompacts_addAwayImageS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:24:54.255141+00:00
-- url     : https://prove2.me/theorems/9e5ee526-22f8-5e07-acb4-f13e4ac955bc
-- title:
--   Godement Section: is Finite Measure On Compacts add Away Image S
-- statement:
--   The Godement Section construction uses the is Finite Measure On Compacts add Away Image S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L129-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L129-L146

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
variable (S : Finset (HeightOneSpectrum (𝓞 K)))
variable {S}

theorem GroundTheory.Automorphic.GodementSection.isFiniteMeasureOnCompacts_addAwayImageS {g : FiniteAdeleRing (𝓞 K) K → ℝ≥0∞}
    (hinv : ∀ a x, g (adeleSingleS S a + x) = g x) (hc : addAwayImageS S g (intS S) ≠ ∞) :
    IsFiniteMeasureOnCompacts (addAwayImageS S g) := by sorry
