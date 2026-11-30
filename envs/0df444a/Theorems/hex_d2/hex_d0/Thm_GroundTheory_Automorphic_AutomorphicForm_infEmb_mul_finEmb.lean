-- Prove2me | Theorems.hex_d2.hex_d0.Thm_GroundTheory_Automorphic_AutomorphicForm_infEmb_mul_finEmb
-- name    : GroundTheory.Automorphic.AutomorphicForm.infEmb_mul_finEmb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:13:09.410017+00:00
-- url     : https://prove2.me/theorems/d2d0b800-d8ab-5f15-aeed-5661ae9b4317
-- title:
--   Automorphic Form: inf Emb mul fin Emb
-- statement:
--   The Automorphic Form construction uses the inf Emb mul fin Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Archimedean.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Archimedean.lean#L107-L112

import Mathlib
import Definitions.hex_8f.hex_44.Def_GroundTheory_AutomorphicForms_GKModules_GKModule
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}

theorem GroundTheory.Automorphic.AutomorphicForm.infEmb_mul_finEmb (g : AdelicGLn.AdelicGL K n) :
    infEmb K n (archEquiv K n (AdelicGLn.prodEquiv K n g).1) *
      finEmb K n (AdelicGLn.prodEquiv K n g).2 = g := by sorry
