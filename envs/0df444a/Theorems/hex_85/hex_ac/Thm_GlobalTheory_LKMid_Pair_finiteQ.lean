-- Prove2me | Theorems.hex_85.hex_ac.Thm_GlobalTheory_LKMid_Pair_finiteQ
-- name    : GlobalTheory.LKMid.Pair.finiteQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:42.900747+00:00
-- url     : https://prove2.me/theorems/85ac85a4-135a-570c-b68c-474751c420f0
-- title:
--   Pair: finite Q
-- statement:
--   The Pair construction uses the finite Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameElementSignAmbiguity.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameElementSignAmbiguity.lean#L10-L10

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameElementSignAmbiguity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid GlobalTheory.LKMid.Pair
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}

theorem GlobalTheory.LKMid.Pair.finiteQ (G : HTGroup p) : Module.Finite ℚ G.C := by sorry
