-- Prove2me | Theorems.hex_69.hex_4d.Thm_GlobalTheory_TensorValue_exists_good_points
-- name    : GlobalTheory.TensorValue.exists_good_points
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:56:27.606109+00:00
-- url     : https://prove2.me/theorems/694d174f-041d-5f48-a972-d83b9d2f6ad3
-- title:
--   Tensor Value: exists good points
-- statement:
--   The Tensor Value construction uses the exists good points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorValueOfTriangularLaw.lean#L121-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorValueOfTriangularLaw.lean#L121-L132

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_ef.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorValueOfTriangularLaw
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

theorem GlobalTheory.TensorValue.exists_good_points {n : ℕ} (la : Fin n → ℕ) (K : Type) [Field K] [CharZero K] :
    ∃ z : Idx la → Matrix (Fin n) (Fin n) K, (∀ k, (z k).det ≠ 0) ∧
      IsUnit (Matrix.of fun i k => bval la i (z k)) := by sorry
