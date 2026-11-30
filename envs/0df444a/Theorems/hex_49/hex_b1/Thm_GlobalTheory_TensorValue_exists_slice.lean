-- Prove2me | Theorems.hex_49.hex_b1.Thm_GlobalTheory_TensorValue_exists_slice
-- name    : GlobalTheory.TensorValue.exists_slice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:56:39.748439+00:00
-- url     : https://prove2.me/theorems/49b1e63d-85c9-53c9-9c0b-ad3dee03ea5f
-- title:
--   Tensor Value: exists slice
-- statement:
--   The Tensor Value construction uses the exists slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorValueOfTriangularLaw.lean#L148-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorValueOfTriangularLaw.lean#L148-L215

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_ef.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorValueOfTriangularLaw
import Theorems.hex_b0.hex_1e.Thm_Formalism_REAL_diagChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.TensorValue
open Formalism.L2.LamCM
variable {T : Type} [Fintype T] [DecidableEq T] (N : T → ℕ) (la : ∀ t, Fin (N t) → ℕ) (K : Type) [Field K]
  [CharZero K]

theorem GlobalTheory.TensorValue.exists_slice (G : MvPolynomial (FrVar N) K)
    (hG : ∀ y b : ∀ t, Matrix (Fin (N t)) (Fin (N t)) K, (∀ t, (y t).det ≠ 0) →
      (∀ t, (b t).BlockTriangular id ∧ ∀ i, b t i i ≠ 0) →
      evalFr G (fun t => y t * b t) = (∏ t, diagChar (la t) (b t)) * evalFr G y)
    (a : T) (y : ∀ t, Matrix (Fin (N t)) (Fin (N t)) K) (hy : ∀ t, (y t).det ≠ 0) :
    ∃ c : Idx (la a) → K, ∀ w, evalFr G (Function.update y a w) = ∑ i, c i * bval (la a) i w := by sorry
