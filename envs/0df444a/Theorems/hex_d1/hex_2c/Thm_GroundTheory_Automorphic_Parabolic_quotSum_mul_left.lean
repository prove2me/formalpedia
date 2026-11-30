-- Prove2me | Theorems.hex_d1.hex_2c.Thm_GroundTheory_Automorphic_Parabolic_quotSum_mul_left
-- name    : GroundTheory.Automorphic.Parabolic.quotSum_mul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T12:01:37.278934+00:00
-- url     : https://prove2.me/theorems/d12cb121-c180-43ca-9d80-8eaf6b66d8b9
-- title:
--   Parabolic: quot Sum mul left
-- statement:
--   The Parabolic construction uses the quot Sum mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalSplittingSums.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalSplittingSums.lean#L30-L41

import Mathlib
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_5b.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalSplittingSums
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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function
open scoped Pointwise
variable {G : Type*} [Group G] (H : Subgroup G) {M : Type*} [AddCommMonoid M]
variable {H}

theorem GroundTheory.Automorphic.Parabolic.quotSum_mul_left {Φ : G → M} (hΦ : ∀ g, ∀ h ∈ H, Φ (g * h) = Φ g) (x : G) :
    quotSum H (fun g => Φ (x * g)) = quotSum H Φ := by sorry
