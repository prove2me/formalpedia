-- Prove2me | Theorems.hex_bd.hex_f4.Thm_P2M_GroundTheory_Heights__Theta_IsWeilCell_not_exists_monoidHom_zero_14321fd0fed4
-- name    : P2M_GroundTheory_Heights__Theta_IsWeilCell_not_exists_monoidHom_zero_14321fd0fed4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:40.68841+00:00
-- url     : https://prove2.me/theorems/bdf495ba-9537-4e52-bb93-0de753b9b447
-- title:
--   P2 M Ground Theory Heights  Theta Is Weil Cell not exists monoid Hom zero 14321fd0fed4: P2 M Ground Theory Heights  Theta Is Weil Cell not exists monoid Hom zero 14321fd0fed4
-- statement:
--   The P2 M Ground Theory Heights  Theta Is Weil Cell not exists monoid Hom zero 14321fd0fed4 construction uses the P2 M Ground Theory Heights  Theta Is Weil Cell not exists monoid Hom zero 14321fd0fed4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L224-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L224-L231

import Mathlib
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open scoped Pointwise
open GroundTheory.Heights₂.Theta.IsWeilCell
variable {G : Type*} [Group G] {Ω : Set G}
variable {M : Type*} [Semigroup M] {R : G → M}
variable {N : Type*} [Monoid N] {S : G → N}

theorem P2M_GroundTheory_Heights__Theta_IsWeilCell_not_exists_monoidHom_zero_14321fd0fed4 (G : Type*) [Group G] :
    IsWeilCell (Set.univ : Set G) ∧ IsMulOn (Set.univ : Set G) (fun _ => (0 : ℕ)) ∧
      ¬ ∃ Φ : G →* ℕ, ∀ x ∈ (Set.univ : Set G), Φ x = 0 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsWeilCell».«not_exists_monoidHom_zero» := P2M_GroundTheory_Heights__Theta_IsWeilCell_not_exists_monoidHom_zero_14321fd0fed4
