-- Prove2me | Theorems.hex_ca.hex_9f.Thm_GlobalTheory_HolDS_blockOrd_finSumFinEquiv
-- name    : GlobalTheory.HolDS.blockOrd_finSumFinEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:17:14.395451+00:00
-- url     : https://prove2.me/theorems/ca9f8de1-b10a-5e39-a833-e496a083948d
-- title:
--   Hol DS: block Ord fin Sum Fin Equiv
-- statement:
--   The Hol DS construction uses the block Ord fin Sum Fin Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BlockOrdFinSumFinEquiv.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BlockOrdFinSumFinEquiv.lean#L10-L19

import Mathlib
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_62.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BlockOrdFinSumFinEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.HolDS Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HolDS

theorem GlobalTheory.HolDS.blockOrd_finSumFinEquiv (p q : ℕ) :
    GlobalTheory.RealPar.BlockOrd (p := p) (q := q) finSumFinEquiv (fun i => (finSumFinEquiv.symm i).isLeft) := by sorry
