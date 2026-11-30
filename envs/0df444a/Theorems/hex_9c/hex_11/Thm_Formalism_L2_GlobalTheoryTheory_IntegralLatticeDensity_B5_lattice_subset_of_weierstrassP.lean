-- Prove2me | Theorems.hex_9c.hex_11.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_lattice_subset_of_weierstrassP
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.lattice_subset_of_weierstrassP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:20:49.570149+00:00
-- url     : https://prove2.me/theorems/9c116fed-22cb-5db7-a1b0-008df92f928f
-- title:
--   B5: lattice subset of weierstrass P
-- statement:
--   The B5 construction uses the lattice subset of weierstrass P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/WeierstrassPEventuallyEqNhdsNEOfZero.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/WeierstrassPEventuallyEqNhdsNEOfZero.lean#L35-L44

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.lattice_subset_of_weierstrassP (L L' : PeriodPair)
    (h : L.weierstrassP =ᶠ[𝓝[≠] 0] L'.weierstrassP) :
    (L.lattice : Set ℂ) ⊆ L'.lattice := by sorry
