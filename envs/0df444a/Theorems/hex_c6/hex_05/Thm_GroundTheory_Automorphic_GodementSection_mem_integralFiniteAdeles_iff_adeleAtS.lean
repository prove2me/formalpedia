-- Prove2me | Theorems.hex_c6.hex_05.Thm_GroundTheory_Automorphic_GodementSection_mem_integralFiniteAdeles_iff_adeleAtS
-- name    : GroundTheory.Automorphic.GodementSection.mem_integralFiniteAdeles_iff_adeleAtS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:30:32.593539+00:00
-- url     : https://prove2.me/theorems/c605f493-03fb-4e9f-a41e-aad2ba8ec51d
-- title:
--   Godement Section: mem integral Finite Adeles iff adele At S
-- statement:
--   The Godement Section construction uses the mem integral Finite Adeles iff adele At S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L302-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L302-L311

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

theorem GroundTheory.Automorphic.GodementSection.mem_integralFiniteAdeles_iff_adeleAtS (x : FiniteAdeleRing (𝓞 K) K) :
    x ∈ integralFiniteAdeles (𝓞 K) K ↔ adeleAtS S x ∈ intS S ∧ x ∈ awayIntegral S := by sorry
