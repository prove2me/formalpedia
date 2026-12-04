-- Prove2me | Theorems.hex_a2.hex_97.Thm_GlobalTheory_FockSplit_linePos_jS
-- name    : GlobalTheory.FockSplit.linePos_jS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:00:17.300971+00:00
-- url     : https://prove2.me/theorems/a297922d-783f-5179-b8ce-df741b0d489e
-- title:
--   Fock Split: line Pos j S
-- statement:
--   The Fock Split construction uses the line Pos j S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroEquivariantPairingHasForm.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroEquivariantPairingHasForm.lean#L35-L36

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.FockSplit
variable {P Q R S : ℕ}

theorem GlobalTheory.FockSplit.linePos_jS (l : Ln P Q 0 S) : linePos (jS P Q R S l) = linePos l := by sorry
