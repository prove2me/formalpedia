-- Prove2me | Theorems.hex_b4.hex_14.Thm_UpperTheory_Reformulated_B_P6_r96a_ennreal_sqrt_sq
-- name    : UpperTheory.Reformulated.B.P6.r96a.ennreal_sqrt_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:16:51.323317+00:00
-- url     : https://prove2.me/theorems/b414b4f6-ad8c-5bb8-a2d4-b16b1938ce29
-- title:
--   r96a: ennreal sqrt sq
-- statement:
--   The r96a construction uses the ennreal sqrt sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/EnnrealRpowTwoEqSq.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/EnnrealRpowTwoEqSq.lean#L12-L13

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

theorem UpperTheory.Reformulated.B.P6.r96a.ennreal_sqrt_sq (x : ENNReal) : (x ^ (1/2 : ℝ)) ^ 2 = x := by sorry
