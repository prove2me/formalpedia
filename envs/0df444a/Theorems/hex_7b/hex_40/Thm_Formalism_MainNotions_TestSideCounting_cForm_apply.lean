-- Prove2me | Theorems.hex_7b.hex_40.Thm_Formalism_MainNotions_TestSideCounting_cForm_apply
-- name    : Formalism.MainNotions.TestSideCounting.cForm_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:01:54.516418+00:00
-- url     : https://prove2.me/theorems/7b40d6d8-871e-5ace-84bf-180b65c28500
-- title:
--   Test Side Counting: c Form apply
-- statement:
--   The Test Side Counting construction uses the c Form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FRSmulRight.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FRSmulRight.lean#L53-L54

import Definitions.hex_67.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_MemHdIff
import Definitions.hex_56.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FRSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL)
open Formalism.L2.G.Model.TS (fockR)

theorem Formalism.MainNotions.TestSideCounting.cForm_apply (K : Type) [Field K] (m : ℕ) (vec : Bool) (d : ℕ) (β s : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K)
    (P Q : VV K m d) : cForm K m vec d β s P Q = fockR (thV K m vec d P * s) (thV K m vec d Q * β) := by sorry
