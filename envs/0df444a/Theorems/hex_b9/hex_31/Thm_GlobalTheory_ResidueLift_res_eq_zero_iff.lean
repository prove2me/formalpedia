-- Prove2me | Theorems.hex_b9.hex_31.Thm_GlobalTheory_ResidueLift_res_eq_zero_iff
-- name    : GlobalTheory.ResidueLift.res_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:36:38.51561+00:00
-- url     : https://prove2.me/theorems/b931e68d-6f41-5b84-92d8-b6339d8cdafd
-- title:
--   Residue Lift: res eq zero iff
-- statement:
--   The Residue Lift construction uses the res eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisLiftResidueCongruencePadic.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisLiftResidueCongruencePadic.lean#L10-L12

import Mathlib
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgEquivLiftResiduePadicAlgClStatement
import Definitions.hex_a8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingEquivExtendingOfKerLeStatement
import Definitions.hex_4c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisLiftResidueCongruencePadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ResidueLift
open IsLocalRing

theorem GlobalTheory.ResidueLift.res_eq_zero_iff {l : ℕ} [Fact l.Prime] (x : GlobalTheory.ZJ.OO l) :
    residue (GlobalTheory.ZJ.OO l) x = 0 ↔ ‖(x : PadicAlgCl l)‖ < 1 := by sorry
