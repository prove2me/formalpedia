-- Prove2me | Theorems.hex_7e.hex_7a.Thm_GlobalTheory_ActPolyCoeff_eval_detL
-- name    : GlobalTheory.ActPolyCoeff.eval_detL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:54:39.054185+00:00
-- url     : https://prove2.me/theorems/7e7afcfa-f8b8-51f4-9ecd-cc19c6d98cda
-- title:
--   Act Poly Coeff: eval det L
-- statement:
--   The Act Poly Coeff construction uses the eval det L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightActionMatrixCoeffPolynomialInEntries.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightActionMatrixCoeffPolynomialInEntries.lean#L51-L56

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_c8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightActionMatrixCoeffPolynomialInEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.ActPolyCoeff
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem GlobalTheory.ActPolyCoeff.eval_detL (g : ι → GL (Fin n) K) (τ : ι) :
    MvPolynomial.eval (evPt g) (detL τ) = ((g τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det := by sorry
