-- Prove2me | Theorems.hex_8a.hex_52.Thm_GlobalTheory_FockRepr_bargmann_repr
-- name    : GlobalTheory.FockRepr.bargmann_repr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:37:44.791681+00:00
-- url     : https://prove2.me/theorems/8a52af17-3b80-57e7-84e2-b1cf33da7111
-- title:
--   Fock Repr: bargmann repr
-- statement:
--   The Fock Repr construction uses the bargmann repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockBargmannReproducingFormula.lean#L30-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockBargmannReproducingFormula.lean#L30-L118

import Mathlib
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianConjMonomialMomentEqTaylorCoefficientStatement
import Definitions.hex_a0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumFinsuppProdPowDivFactorialExpStatement
import Definitions.hex_36.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTaylorSeriesDerivAtOriginCoordinateSpaceStatement
import Definitions.hex_6a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableGaussianExpLinearNormTermComplexMatrixStatement
import Definitions.hex_ff.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockBargmannReproducingFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
open GlobalTheory GlobalTheory.FockRepr

theorem GlobalTheory.FockRepr.bargmann_repr : ∀ (ι : Type) [Fintype ι] (a b : ℕ) (c : ι → ℝ), (∀ τ, 0 < c τ) → ∀ G : VCx ι a b → ℂ, Differentiable ℂ G → (∃ M : ℝ, ∀ z, ‖G z‖ ≤ M * Real.exp (gq c z / 2)) → ∀ z₀, G z₀ = ((∏ τ, (c τ / Real.pi) ^ (a * b) : ℝ) : ℂ) * ∫ z, Complex.exp (bk c z₀ z) * (Real.exp (-gq c z) : ℂ) * G z := by sorry
