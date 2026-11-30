-- Prove2me | Theorems.hex_93.hex_11.Thm_UpperTheory_Reformulated_B_P6_r96a_ennreal_rpow_two_eq_sq
-- name    : UpperTheory.Reformulated.B.P6.r96a.ennreal_rpow_two_eq_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:19:10.771562+00:00
-- url     : https://prove2.me/theorems/9311bddd-144c-502c-a1bb-9059027a45de
-- title:
--   r96a: ennreal rpow two eq sq
-- statement:
--   The r96a construction uses the ennreal rpow two eq sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/EnnrealRpowTwoEqSq.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/EnnrealRpowTwoEqSq.lean#L15-L16

import Mathlib
import Definitions.hex_d1.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_EnnrealRpowTwoEqSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.P6 UpperTheory.Reformulated.B.P6.r96a
open scoped MeasureTheory ENNReal LE HPow NPow Monoid Semiring CommSemiring HMul Distrib OfNat

theorem UpperTheory.Reformulated.B.P6.r96a.ennreal_rpow_two_eq_sq (x : ENNReal) : x ^ (2:ℝ) = x ^ 2 := by sorry
