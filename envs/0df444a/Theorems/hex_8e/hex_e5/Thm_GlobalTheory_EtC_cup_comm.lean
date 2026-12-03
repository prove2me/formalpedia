-- Prove2me | Theorems.hex_8e.hex_e5.Thm_GlobalTheory_EtC_cup_comm
-- name    : GlobalTheory.EtC.cup_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:27:20.921394+00:00
-- url     : https://prove2.me/theorems/8ee54dc8-f015-5923-8148-6af9698ba429
-- title:
--   Et C: cup comm
-- statement:
--   The Et C construction uses the cup comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCupProductGradedComm.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCupProductGradedComm.lean#L26-L33

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_36.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupGradedCommOfIsFlipStatement
import Definitions.hex_5d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFlipSheafComplexPairingStatement
import Definitions.hex_83.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistResolutionPairingSpecAndCupUniqueStatement
import Definitions.hex_fc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductGradedComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.cup_comm (q : ℕ) [NeZero q] (E : Spc) {n m i j : ℤ} (a : Ht q E n i) (b : Ht q E m j) :
    cup q a b = (n * m).negOnePow • (cup q b a).cast (by ring) (by ring) := by sorry
