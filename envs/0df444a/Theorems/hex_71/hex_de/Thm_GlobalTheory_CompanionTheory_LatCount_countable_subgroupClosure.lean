-- Prove2me | Theorems.hex_71.hex_de.Thm_GlobalTheory_CompanionTheory_LatCount_countable_subgroupClosure
-- name    : GlobalTheory.CompanionTheory.LatCount.countable_subgroupClosure
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:24.614328+00:00
-- url     : https://prove2.me/theorems/71de1868-e79b-59f6-9017-0d4b546e81af
-- title:
--   Lat Count: countable subgroup Closure
-- statement:
--   The Lat Count construction uses the countable subgroup Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CountableSubgroupClosure.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CountableSubgroupClosure.lean#L9-L22

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_94.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountableSubgroupClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCount

theorem GlobalTheory.CompanionTheory.LatCount.countable_subgroupClosure {G : Type*} [Group G] (s : Set G) (hs : s.Countable) :
    ((Subgroup.closure s : Subgroup G) : Set G).Countable := by sorry
