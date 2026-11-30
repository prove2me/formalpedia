-- Prove2me | Theorems.hex_b8.hex_60.Thm_GlobalTheory_T_strictInterlace_ganGrossPrasad_big_small
-- name    : GlobalTheory.T.strictInterlace_ganGrossPrasad_big_small
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:50:41.457937+00:00
-- url     : https://prove2.me/theorems/b86095cb-56df-5512-a6f8-ca095fee9516
-- title:
--   T: strict Interlace gan Gross Prasad big small
-- statement:
--   The T construction uses the strict Interlace gan Gross Prasad big small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StrictInterlaceGanGrossPrasadBigSmallStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StrictInterlaceGanGrossPrasadBigSmallStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StrictInterlaceGanGrossPrasadBigSmall
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StrictInterlaceGanGrossPrasadBigSmallStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.strictInterlace_ganGrossPrasad_big_small : ∀ (S : Sizes) (Q : Entries S), Q.Good → GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries.Interlace Q.bigPar Q.smallPar := by sorry
