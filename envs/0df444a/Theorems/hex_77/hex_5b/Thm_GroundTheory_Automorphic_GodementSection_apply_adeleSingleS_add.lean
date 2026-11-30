-- Prove2me | Theorems.hex_77.hex_5b.Thm_GroundTheory_Automorphic_GodementSection_apply_adeleSingleS_add
-- name    : GroundTheory.Automorphic.GodementSection.apply_adeleSingleS_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:21:14.228979+00:00
-- url     : https://prove2.me/theorems/775b5b5b-132e-5b22-bee7-b39cc244e012
-- title:
--   Godement Section: apply adele Single S add
-- statement:
--   The Godement Section construction uses the apply adele Single S add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L69-L75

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

theorem GroundTheory.Automorphic.GodementSection.apply_adeleSingleS_add {E : Type*} {G : FiniteAdeleRing (𝓞 K) K → E}
    (hG : ∀ x x', (∀ w ∉ S, x w = x' w) → G x = G x')
    (a : (v : S) → v.1.adicCompletion K) (x : FiniteAdeleRing (𝓞 K) K) :
    G (adeleSingleS S a + x) = G x := by sorry
