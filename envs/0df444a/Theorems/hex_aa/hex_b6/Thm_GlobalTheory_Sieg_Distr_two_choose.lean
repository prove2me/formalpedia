-- Prove2me | Theorems.hex_aa.hex_b6.Thm_GlobalTheory_Sieg_Distr_two_choose
-- name    : GlobalTheory.Sieg.Distr.two_choose
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:40:48.544061+00:00
-- url     : https://prove2.me/theorems/aab6cadc-eb4f-4682-bc98-693c670bc33e
-- title:
--   Distr: two choose
-- statement:
--   The Distr construction uses the two choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdSmoothedThetaQProductDistribution.lean#L126-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdSmoothedThetaQProductDistribution.lean#L126-L132

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdSmoothedThetaQProductDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
noncomputable section
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Distr
open Filter Topology Finset

theorem GlobalTheory.Sieg.Distr.two_choose (k : ℕ) : 2 * (k.choose 2 : ℤ) = k * (k - 1) := by sorry
