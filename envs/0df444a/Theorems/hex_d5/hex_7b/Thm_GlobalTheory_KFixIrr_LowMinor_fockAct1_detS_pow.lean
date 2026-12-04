-- Prove2me | Theorems.hex_d5.hex_7b.Thm_GlobalTheory_KFixIrr_LowMinor_fockAct1_detS_pow
-- name    : GlobalTheory.KFixIrr.LowMinor.fockAct1_detS_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:12:36.577927+00:00
-- url     : https://prove2.me/theorems/d57b3c93-7954-5fab-8309-a9a9024825db
-- title:
--   Low Minor: fock Act1 det S pow
-- statement:
--   The Low Minor construction uses the fock Act1 det S pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentNonzero.lean#L42-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentNonzero.lean#L42-L77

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

theorem GlobalTheory.KFixIrr.LowMinor.fockAct1_detS_pow (h : Q ≤ S) (k' : ℕ) (i j : Ix P Q) (hij : sameBlock i j) :
    fockAct1 P Q 0 S (Eab i j) (detS P Q S h ^ k') =
      (if i = j then Sum.elim (fun _ => -((S : ℂ) / 2)) (fun _ => (k' : ℂ) + (S : ℂ) / 2) i else 0) •
        detS P Q S h ^ k' := by sorry
