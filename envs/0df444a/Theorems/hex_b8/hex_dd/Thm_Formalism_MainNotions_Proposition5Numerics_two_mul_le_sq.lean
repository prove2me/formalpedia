-- Prove2me | Theorems.hex_b8.hex_dd.Thm_Formalism_MainNotions_Proposition5Numerics_two_mul_le_sq
-- name    : Formalism.MainNotions.Proposition5Numerics.two_mul_le_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T21:01:54.561723+00:00
-- url     : https://prove2.me/theorems/b8dd94d4-bc07-58ef-b985-fd6c11816e3e
-- title:
--   Proposition5 Numerics: two mul le sq
-- statement:
--   The Proposition5 Numerics construction uses the two mul le sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LeOfOneLeMul.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LeOfOneLeMul.lean#L16-L16

import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData

theorem Formalism.MainNotions.Proposition5Numerics.two_mul_le_sq (a : ℝ) (h : 2 ≤ a) : 2 * a ≤ a ^ 2 := by sorry
