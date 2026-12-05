-- Prove2me | Theorems.hex_91.hex_4c.Thm_GlobalTheory_KFixIrr_LowMinor_fockAct1_detR_pow
-- name    : GlobalTheory.KFixIrr.LowMinor.fockAct1_detR_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:11:29.021754+00:00
-- url     : https://prove2.me/theorems/914c81d6-ee4a-5527-b22b-8ae69e74ae87
-- title:
--   Low Minor: fock Act1 det R pow
-- statement:
--   The Low Minor construction uses the fock Act1 det R pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentNonzero.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentNonzero.lean#L20-L40

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_18.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExists
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLower
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.FockSplit
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.LowMinor
variable {P Q R S : ℕ}

theorem GlobalTheory.KFixIrr.LowMinor.fockAct1_detR_pow (h : P ≤ R) (k : ℕ) (i j : Ix P Q) (hij : sameBlock i j) :
    fockAct1 P Q R 0 (Eab i j) (detR P Q R h ^ k) =
      (if i = j then Sum.elim (fun _ => (k : ℂ) + (R : ℂ) / 2) (fun _ => -((R : ℂ) / 2)) i else 0) •
        detR P Q R h ^ k := by sorry
