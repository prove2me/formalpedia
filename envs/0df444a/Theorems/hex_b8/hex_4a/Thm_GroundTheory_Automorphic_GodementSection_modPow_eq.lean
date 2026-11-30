-- Prove2me | Theorems.hex_b8.hex_4a.Thm_GroundTheory_Automorphic_GodementSection_modPow_eq
-- name    : GroundTheory.Automorphic.GodementSection.modPow_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:24:23.91796+00:00
-- url     : https://prove2.me/theorems/b84ab87a-3c3b-5eed-a5f7-346945b70513
-- title:
--   Godement Section: mod Pow eq
-- statement:
--   The Godement Section construction uses the mod Pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L42-L45

import Mathlib
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GodementSection.modPow_eq (x : IdeleGroup K) (s : ℂ) :
    modPow x s = ((infMod (toInfinite K x) : ℝ) : ℂ) ^ s * ((finMod (toFinite K x) : ℝ) : ℂ) ^ s := by sorry
