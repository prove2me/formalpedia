-- Prove2me | Theorems.hex_85.hex_f5.Thm_GlobalTheory_FlagPoly_FunctionalForm_functional_form
-- name    : GlobalTheory.FlagPoly.FunctionalForm.functional_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:57:26.804931+00:00
-- url     : https://prove2.me/theorems/85f5eb0b-bd65-4391-a274-e9030543eb0b
-- title:
--   Functional Form: functional form
-- statement:
--   The Functional Form construction uses the functional form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ErrorFunctionalCoefficientBounded.lean#L47-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ErrorFunctionalCoefficientBounded.lean#L47-L67

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_59.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalLinearRootPowerStatement
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormPowEqSumMonomial
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ErrorFunctionalCoefficientBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.FunctionalForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagPoly.FunctionalForm.functional_form : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (PP hh : Pol ι N →ₗ[ℝ] ℝ) (vol c : ℝ) (al be : ι → ℝ) (E : Pol ι N), CoefLe E c → (∀ lam, PP (linRoot lam ^ (dimFl ι N + 1)) = vol * (hh (linRoot lam ^ (dimFl ι N + 1)) + ((dimFl ι N : ℝ) + 1) * flagDeg ι N lam * ev lam (invForm j al be)) + ev lam E) → ∃ EE : Pol ι N →ₗ[ℝ] ℝ, (∀ m : (ι × Fin N) →₀ ℕ, m.degree = dimFl ι N + 1 → |EE (monomial m 1)| ≤ c) ∧ ∀ F : Pol ι N, PP F = vol * (hh F - ∑ τ, (al τ - be τ) * shF j τ F - ∑ τ, be τ * totF τ F) + EE F := by sorry
