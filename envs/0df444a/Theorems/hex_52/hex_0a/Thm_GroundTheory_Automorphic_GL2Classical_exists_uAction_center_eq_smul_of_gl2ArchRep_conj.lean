-- Prove2me | Theorems.hex_52.hex_0a.Thm_GroundTheory_Automorphic_GL2Classical_exists_uAction_center_eq_smul_of_gl2ArchRep_conj
-- name    : GroundTheory.Automorphic.GL2Classical.exists_uAction_center_eq_smul_of_gl2ArchRep_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:39.693993+00:00
-- url     : https://prove2.me/theorems/520a4ddd-47dc-5086-8b5c-a0fc10c6ea59
-- title:
--   GL2 Classical: exists u Action center eq smul of gl2 Arch Rep conj
-- statement:
--   The GL2 Classical construction uses the exists u Action center eq smul of gl2 Arch Rep conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L246-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L246-L253

import Mathlib
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing

theorem GroundTheory.Automorphic.GL2Classical.exists_uAction_center_eq_smul_of_gl2ArchRep_conj {φ : archSmooth ℚ 2}
    (g : (HarishChandra.gl 2)ˣ) (lam : Fin 2 → ℂ)
    (hup : ∀ a, HarishChandra.IsUpper a → gl2ArchRep (HarishChandra.conjU g (HarishChandra.e a)) φ = 0)
    (hH : ∀ k, gl2ArchRep (HarishChandra.conjU g (HarishChandra.e (k, k))) φ = lam k • φ)
    {z : UEnv ℚ 2} (hz : z ∈ (isExpLieAlgebra ℚ 2).centerU) :
    ∃ c : ℂ, uAction z φ = c • φ := by sorry
