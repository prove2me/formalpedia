-- Prove2me | Theorems.hex_58.hex_05.Thm_GlobalTheory_TensorValue_eq_zero_of_evalAt
-- name    : GlobalTheory.TensorValue.eq_zero_of_evalAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:28:04.476167+00:00
-- url     : https://prove2.me/theorems/58058e17-e53f-5e22-940a-30cb80eb9851
-- title:
--   Tensor Value: eq zero of eval At
-- statement:
--   The Tensor Value construction uses the eq zero of eval At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorValueOfTriangularLaw.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorValueOfTriangularLaw.lean#L29-L40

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

theorem GlobalTheory.TensorValue.eq_zero_of_evalAt {n : ℕ} {K : Type} [Field K] [Infinite K] (p : Pol n K)
    (h : ∀ w : Matrix (Fin n) (Fin n) K, w.det ≠ 0 → DualWeyl.evalAt w p = 0) : p = 0 := by sorry
