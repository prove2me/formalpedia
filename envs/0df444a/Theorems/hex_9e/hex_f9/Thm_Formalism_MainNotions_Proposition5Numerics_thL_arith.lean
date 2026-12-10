-- Prove2me | Theorems.hex_9e.hex_f9.Thm_Formalism_MainNotions_Proposition5Numerics_thL_arith
-- name    : Formalism.MainNotions.Proposition5Numerics.thL_arith
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:41:16.368366+00:00
-- url     : https://prove2.me/theorems/9ef93ac5-2423-5e48-ac48-9246181d58fe
-- title:
--   Proposition5 Numerics: th L arith
-- statement:
--   The Proposition5 Numerics construction uses the th L arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickCore.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickCore.lean#L17-L18

import Definitions.hex_a0.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickVal
import Definitions.hex_37.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickCore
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.Proposition5Numerics.thL_arith (a b c : ℝ) (h1 : 3 / 8 * a < b / 2) (h2 : b / 2 ≤ c) : 0 < c - 3 / 8 * a := by sorry
