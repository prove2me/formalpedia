-- Prove2me | Theorems.hex_b2.hex_9b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_weierstrassP_eventuallyEq_nhdsNE_of_zero
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.weierstrassP_eventuallyEq_nhdsNE_of_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:21:45.528145+00:00
-- url     : https://prove2.me/theorems/b29bb4b5-faf3-5304-9c48-71a580a3990a
-- title:
--   B5: weierstrass P eventually Eq nhds NE of zero
-- statement:
--   The B5 construction uses the weierstrass P eventually Eq nhds NE of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/WeierstrassPEventuallyEqNhdsNEOfZero.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/WeierstrassPEventuallyEqNhdsNEOfZero.lean#L14-L31

import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_09.hex_2d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_WeierstrassPEventuallyEqNhdsNEOfZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive)
open Formalism.MainNotions.TaylorLogMetric (lamOf)
open Filter Topology

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.weierstrassP_eventuallyEq_nhdsNE_of_zero (L L' : PeriodPair)
    (h : L.weierstrassP =ᶠ[𝓝[≠] 0] L'.weierstrassP) (x : ℂ) :
    L.weierstrassP =ᶠ[𝓝[≠] x] L'.weierstrassP := by sorry
