-- Prove2me | Theorems.hex_d1.hex_9b.Thm_Formalism_MainNotions_PairMembershipBlocks_Ar_arith1
-- name    : Formalism.MainNotions.PairMembershipBlocks.Ar.arith1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:54:44.852185+00:00
-- url     : https://prove2.me/theorems/d19bafd9-ac0c-5bbc-b2b7-24c0f48b2e04
-- title:
--   Ar: arith1
-- statement:
--   The Ar construction uses the arith1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/FortyEightBoundArith.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/FortyEightBoundArith.lean#L14-L24

import Definitions.hex_10.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_OldestFar
import Definitions.hex_cb.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FortyEightBoundArith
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.PairMembershipBlocks.Ar

theorem Formalism.MainNotions.PairMembershipBlocks.Ar.arith1 (dw a Bo Yk Pg PL PD sl : ℝ) (hPg : 0 < Pg) (hPL : 0 < PL) (hYk : 0 < Yk) (hBo : 0 ≤ Bo)
    (ha : 0 ≤ a) (h1 : dw ≤ 3 * a / Pg) (h2 : a ≤ Bo * PD) (h3 : PD * PL ≤ Pg) (h4 : 48 * Yk ≤ PL)
    (h5 : Bo / Yk ≤ 2 * sl) : dw ≤ 1 / 8 * sl := by sorry
