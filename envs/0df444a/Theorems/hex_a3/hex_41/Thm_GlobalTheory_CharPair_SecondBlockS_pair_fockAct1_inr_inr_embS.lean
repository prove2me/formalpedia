-- Prove2me | Theorems.hex_a3.hex_41.Thm_GlobalTheory_CharPair_SecondBlockS_pair_fockAct1_inr_inr_embS
-- name    : GlobalTheory.CharPair.SecondBlockS.pair_fockAct1_inr_inr_embS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:08:27.604273+00:00
-- url     : https://prove2.me/theorems/a3417cc3-0c1c-5677-865c-6e20ae300ce1
-- title:
--   Second Block S: pair fock Act1 inr inr emb S
-- statement:
--   The Second Block S construction uses the pair fock Act1 inr inr emb S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointLowerBlock.lean#L109-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointLowerBlock.lean#L109-L130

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

theorem GlobalTheory.CharPair.SecondBlockS.pair_fockAct1_inr_inr_embS (P Q S : ℕ) (h : Q ≤ S) (k' : ℕ) (b b' : Fin Q) (G : Mdl P Q)
    (f : Pol P Q 0 S) :
    pair (fockAct1 P Q 0 S (Eab (Sum.inr b) (Sum.inr b')) f) (embS P Q S h k' G) =
      pair f (embS P Q S h k' (opS P Q S k' (Sum.inr b) (Sum.inr b') G)) := by sorry
