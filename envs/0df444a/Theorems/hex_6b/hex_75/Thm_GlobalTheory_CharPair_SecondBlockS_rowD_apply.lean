-- Prove2me | Theorems.hex_6b.hex_75.Thm_GlobalTheory_CharPair_SecondBlockS_rowD_apply
-- name    : GlobalTheory.CharPair.SecondBlockS.rowD_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:20:52.977514+00:00
-- url     : https://prove2.me/theorems/6b75bcdf-f1be-5cda-9a37-7b3460091a1b
-- title:
--   Second Block S: row D apply
-- statement:
--   The Second Block S construction uses the row D apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointLowerBlock.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointLowerBlock.lean#L34-L37

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_be.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowDerivationChainRule_DetDer
import Definitions.hex_8b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointLowerBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.DefLift.BilFischer
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.SecondBlockS
variable {P Q S : ℕ}

theorem GlobalTheory.CharPair.SecondBlockS.rowD_apply (b b' : Fin Q) (g : Pol P Q 0 S) :
    rowD b b' g = ∑ c : Fin S, X (Sum.inr b', Sum.inr c) * pderiv (Sum.inr b, Sum.inr c) g := by sorry
