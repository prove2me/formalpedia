-- Prove2me | Theorems.hex_ba.hex_d9.Thm_GroundTheory_Automorphic_GodementSection_ideleModule_eq_infMod_mul_finMod
-- name    : GroundTheory.Automorphic.GodementSection.ideleModule_eq_infMod_mul_finMod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:24:40.38018+00:00
-- url     : https://prove2.me/theorems/bad9af4d-3d26-5b3a-8ee9-c8c4a5c54dfa
-- title:
--   Godement Section: idele Module eq inf Mod mul fin Mod
-- statement:
--   The Godement Section construction uses the idele Module eq inf Mod mul fin Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionSplit.lean#L39-L40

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

theorem GroundTheory.Automorphic.GodementSection.ideleModule_eq_infMod_mul_finMod (x : IdeleGroup K) :
    (ideleModule K x : ℝ) = infMod (toInfinite K x) * finMod (toFinite K x) := by sorry
