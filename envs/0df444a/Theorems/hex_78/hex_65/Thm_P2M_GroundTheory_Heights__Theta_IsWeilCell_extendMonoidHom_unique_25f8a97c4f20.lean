-- Prove2me | Theorems.hex_78.hex_65.Thm_P2M_GroundTheory_Heights__Theta_IsWeilCell_extendMonoidHom_unique_25f8a97c4f20
-- name    : P2M_GroundTheory_Heights__Theta_IsWeilCell_extendMonoidHom_unique_25f8a97c4f20
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:32.273073+00:00
-- url     : https://prove2.me/theorems/7865c026-4857-4505-a6a4-a8986c2e5f0e
-- title:
--   P2 M Ground Theory Heights  Theta Is Weil Cell extend Monoid Hom unique 25f8a97c4f20: P2 M Ground Theory Heights  Theta Is Weil Cell extend Monoid Hom unique 25f8a97c4f20
-- statement:
--   The P2 M Ground Theory Heights  Theta Is Weil Cell extend Monoid Hom unique 25f8a97c4f20 construction uses the P2 M Ground Theory Heights  Theta Is Weil Cell extend Monoid Hom unique 25f8a97c4f20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L219-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L219-L222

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

theorem P2M_GroundTheory_Heights__Theta_IsWeilCell_extendMonoidHom_unique_25f8a97c4f20 (hΩ : IsWeilCell Ω) (hS : IsMulOn Ω S) {x₀ : G} (hx₀ : x₀ ∈ Ω)
    (hu : IsUnit (S x₀)) (Φ : G →* N) (hΦ : ∀ x ∈ Ω, Φ x = S x) :
    Φ = hΩ.extendMonoidHom hS hx₀ hu := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsWeilCell».«extendMonoidHom_unique» := P2M_GroundTheory_Heights__Theta_IsWeilCell_extendMonoidHom_unique_25f8a97c4f20
