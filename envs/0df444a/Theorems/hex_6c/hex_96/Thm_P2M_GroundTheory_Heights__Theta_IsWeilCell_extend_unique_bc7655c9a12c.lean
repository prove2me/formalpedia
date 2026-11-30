-- Prove2me | Theorems.hex_6c.hex_96.Thm_P2M_GroundTheory_Heights__Theta_IsWeilCell_extend_unique_bc7655c9a12c
-- name    : P2M_GroundTheory_Heights__Theta_IsWeilCell_extend_unique_bc7655c9a12c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:42.964906+00:00
-- url     : https://prove2.me/theorems/6c96569e-b2f2-40c8-854d-774a83be5935
-- title:
--   P2 M Ground Theory Heights  Theta Is Weil Cell extend unique bc7655c9a12c: P2 M Ground Theory Heights  Theta Is Weil Cell extend unique bc7655c9a12c
-- statement:
--   The P2 M Ground Theory Heights  Theta Is Weil Cell extend unique bc7655c9a12c construction uses the P2 M Ground Theory Heights  Theta Is Weil Cell extend unique bc7655c9a12c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L181-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L181-L186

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

theorem P2M_GroundTheory_Heights__Theta_IsWeilCell_extend_unique_bc7655c9a12c (hΩ : IsWeilCell Ω) (hR : IsMulOn Ω R) (Φ : G →ₙ* M)
    (hΦ : ∀ x ∈ Ω, Φ x = R x) : Φ = hΩ.extend hR := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsWeilCell».«extend_unique» := P2M_GroundTheory_Heights__Theta_IsWeilCell_extend_unique_bc7655c9a12c
