-- Prove2me | Theorems.hex_88.hex_c4.Thm_Formalism_MainNotions_TestSideCounting_letter_operator_matches_row_operator
-- name    : Formalism.MainNotions.TestSideCounting.letter_operator_matches_row_operator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:12:56.7789+00:00
-- url     : https://prove2.me/theorems/88c4ab6d-c39e-51f3-a5e4-b2d6355fd716
-- title:
--   Test Side Counting: letter operator matches row operator
-- statement:
--   The Test Side Counting construction uses the letter operator matches row operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LetterRowOperator.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LetterRowOperator.lean#L16-L27

import Definitions.hex_56.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FRSmulRight
import Definitions.hex_76.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LetterRowOperator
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

theorem Formalism.MainNotions.TestSideCounting.letter_operator_matches_row_operator (hT : RestTheta) (K : Type) [Field K] (m : ℕ) (vec : Bool) (d : ℕ) (a b : Fin (m + 1)) (P : VV K m d) :
    thV K m vec d (letterRowOperator K m vec d a b P) = RE K (m + 1) a b (thV K m vec d P) := by sorry
