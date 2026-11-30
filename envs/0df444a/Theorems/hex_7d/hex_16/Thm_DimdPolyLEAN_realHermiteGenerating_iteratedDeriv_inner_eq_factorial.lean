-- Prove2me | Theorems.hex_7d.hex_16.Thm_DimdPolyLEAN_realHermiteGenerating_iteratedDeriv_inner_eq_factorial
-- name    : DimdPolyLEAN.realHermiteGenerating_iteratedDeriv_inner_eq_factorial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:23:45.653804+00:00
-- url     : https://prove2.me/theorems/7d169269-5d0e-41f7-bd9d-8b9443c75d70
-- title:
--   Dimd Poly LEAN: real Hermite Generating iterated Deriv inner eq factorial
-- statement:
--   The Dimd Poly LEAN construction uses the real Hermite Generating iterated Deriv inner eq factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PhaseRetrieval/DimdPoly/Internal/ExactModulusRecovery.lean#L1931-L1938
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PhaseRetrieval/DimdPoly/Internal/ExactModulusRecovery.lean#L1931-L1938

module
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Definitions.hex_f4.hex_fd.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_ImportedAnalyticInputs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Definitions.hex_9b.hex_7b.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_TensorBasis
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Tactic.NormNum.Parity
public import Definitions.hex_b9.hex_02.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_ExactModulusRecovery
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DimdPolyLEAN
open MeasureTheory FourierTransform
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap ComplexConjugate Nat Topology

theorem DimdPolyLEAN.realHermiteGenerating_iteratedDeriv_inner_eq_factorial
    (n m : ℕ) :
    (∫ t : ℝ,
      iteratedDeriv n (realHermiteGenerating t) 0 *
        iteratedDeriv m (realHermiteGenerating t) 0) =
      if n = m then (Nat.factorial n : ℂ) else 0 := by sorry
