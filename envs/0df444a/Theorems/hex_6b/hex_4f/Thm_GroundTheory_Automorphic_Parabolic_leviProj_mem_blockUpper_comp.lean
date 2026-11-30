-- Prove2me | Theorems.hex_6b.hex_4f.Thm_GroundTheory_Automorphic_Parabolic_leviProj_mem_blockUpper_comp
-- name    : GroundTheory.Automorphic.Parabolic.leviProj_mem_blockUpper_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:18:23.534758+00:00
-- url     : https://prove2.me/theorems/6b4ff34c-1001-4a2e-abb2-4372394d95e8
-- title:
--   Parabolic: levi Proj mem block Upper comp
-- statement:
--   The Parabolic construction uses the levi Proj mem block Upper comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellSurjective.lean#L165-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellSurjective.lean#L165-L173

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Theorems.hex_36.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_leviProj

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
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}

theorem GroundTheory.Automorphic.Parabolic.leviProj_mem_blockUpper_comp {x : GL (Fin n) F} (hxQ : x ∈ blockUpper F n γ)
    (hxP : x ∈ blockUpper F n (β ∘ w)) :
    ((leviProj F n γ ⟨x, hxQ⟩ : levi F n γ) : GL (Fin n) F) ∈ blockUpper F n (β ∘ w) := by sorry
