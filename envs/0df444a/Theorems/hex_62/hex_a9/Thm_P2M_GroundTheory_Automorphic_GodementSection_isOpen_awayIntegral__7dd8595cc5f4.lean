-- Prove2me | Theorems.hex_62.hex_a9.Thm_P2M_GroundTheory_Automorphic_GodementSection_isOpen_awayIntegral__7dd8595cc5f4
-- name    : P2M_GroundTheory_Automorphic_GodementSection_isOpen_awayIntegral__7dd8595cc5f4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:31:39.271903+00:00
-- url     : https://prove2.me/theorems/62a90309-d614-5a1c-b154-e46aaab22510
-- title:
--   P2 M Ground Theory Automorphic Godement Section is Open away Integral  7dd8595cc5f4: P2 M Ground Theory Automorphic Godement Section is Open away Integral  7dd8595cc5f4
-- statement:
--   The P2 M Ground Theory Automorphic Godement Section is Open away Integral  7dd8595cc5f4 construction uses the P2 M Ground Theory Automorphic Godement Section is Open away Integral  7dd8595cc5f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L313-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/FiniteAdeleDecomp.lean#L313-L315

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

theorem P2M_GroundTheory_Automorphic_GodementSection_isOpen_awayIntegral__7dd8595cc5f4 (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MeasurableSet (awayIntegral S : Set (FiniteAdeleRing (𝓞 K) K)) := by sorry

alias «GroundTheory».«Automorphic».«GodementSection».«isOpen_awayIntegral'» := P2M_GroundTheory_Automorphic_GodementSection_isOpen_awayIntegral__7dd8595cc5f4
