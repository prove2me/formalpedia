-- Prove2me | Theorems.hex_7b.hex_78.Thm_GlobalTheory_Mean4_tendsto_zero_of_monomials
-- name    : GlobalTheory.Mean4.tendsto_zero_of_monomials
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:45:59.346509+00:00
-- url     : https://prove2.me/theorems/7b78e05e-3fa0-533f-8669-b691f8a28df0
-- title:
--   Mean4: tendsto zero of monomials
-- statement:
--   The Mean4 construction uses the tendsto zero of monomials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShapeFinalOfShapeChange.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShapeFinalOfShapeChange.lean#L10-L26

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_95.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ErrorFunctionalCoefficientBoundedStatement
import Definitions.hex_e1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeFinalOfShapeChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.tendsto_zero_of_monomials {σ : Type} (n : ℕ) (EE : ℕ → MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (h : ∀ m : σ →₀ ℕ, m.degree = n → Tendsto (fun B => EE B (monomial m 1)) atTop (𝓝 0))
    (F : MvPolynomial σ ℝ) (hF : F.IsHomogeneous n) : Tendsto (fun B => EE B F) atTop (𝓝 0) := by sorry
