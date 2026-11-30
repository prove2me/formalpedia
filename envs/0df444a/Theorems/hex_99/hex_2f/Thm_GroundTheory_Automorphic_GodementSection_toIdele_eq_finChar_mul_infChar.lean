-- Prove2me | Theorems.hex_99.hex_2f.Thm_GroundTheory_Automorphic_GodementSection_toIdele_eq_finChar_mul_infChar
-- name    : GroundTheory.Automorphic.GodementSection.toIdele_eq_finChar_mul_infChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:24:38.509228+00:00
-- url     : https://prove2.me/theorems/992f6417-2a6e-5d34-9bd7-461a459e9d28
-- title:
--   Godement Section: to Idele eq fin Char mul inf Char
-- statement:
--   The Godement Section construction uses the to Idele eq fin Char mul inf Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L34-L37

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

theorem GroundTheory.Automorphic.GodementSection.toIdele_eq_finChar_mul_infChar (χ : HeckeCharacter K) (x : IdeleGroup K) :
    χ.toIdele x = finChar χ (toFinite K x) * infChar χ (toInfinite K x) := by sorry
