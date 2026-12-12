-- Prove2me | Theorems.hex_6f.hex_92.Thm_Formalism_MainNotions_Proposition5Numerics_vb_arith1
-- name    : Formalism.MainNotions.Proposition5Numerics.vb_arith1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:16:01.134267+00:00
-- url     : https://prove2.me/theorems/6f92c408-2975-52c7-a961-3f14771baeee
-- title:
--   Proposition5 Numerics: vb arith1
-- statement:
--   The Proposition5 Numerics construction uses the vb arith1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembVB.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembVB.lean#L12-L12

import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
import Definitions.hex_2e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembVB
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

theorem Formalism.MainNotions.Proposition5Numerics.vb_arith1 (T s c : ℝ) (hc : 0 ≤ c) : T - s / 2 - 60 * c ≤ T - s / 8 - 3 / 8 * s - 24 * c := by sorry
