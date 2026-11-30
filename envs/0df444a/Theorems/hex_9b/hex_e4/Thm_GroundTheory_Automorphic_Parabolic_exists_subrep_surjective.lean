-- Prove2me | Theorems.hex_9b.hex_e4.Thm_GroundTheory_Automorphic_Parabolic_exists_subrep_surjective
-- name    : GroundTheory.Automorphic.Parabolic.exists_subrep_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:24:03.027354+00:00
-- url     : https://prove2.me/theorems/9be4b8df-5502-557c-964c-a8c74e276c1b
-- title:
--   Parabolic: exists subrep surjective
-- statement:
--   The Parabolic construction uses the exists subrep surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L289-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L289-L308

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {m : ℕ}

theorem GroundTheory.Automorphic.Parabolic.exists_subrep_surjective {G : Type*} [Group G] {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] {ρ₁ : Representation ℂ G V₁}
    {ρ₂ : Representation ℂ G V₂} (p : Representation.IntertwiningMap ρ₁ ρ₂)
    (hp : Function.Surjective p) (A : Subrepresentation ρ₂) :
    ∃ (D : Subrepresentation ρ₁) (r : Representation.IntertwiningMap D.toRepresentation
      A.toRepresentation), Function.Surjective r := by sorry
