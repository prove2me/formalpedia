-- Prove2me | Theorems.hex_a1.hex_e4.Thm_DimdPolyLEAN_realHermiteTensorRep_inner_of_realHermite1D_inner
-- name    : DimdPolyLEAN.realHermiteTensorRep_inner_of_realHermite1D_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:24:26.78731+00:00
-- url     : https://prove2.me/theorems/a1e4315d-bd19-4960-baa8-9fa176cced16
-- title:
--   Dimd Poly LEAN: real Hermite Tensor Rep inner of real Hermite1 D inner
-- statement:
--   The Dimd Poly LEAN construction uses the real Hermite Tensor Rep inner of real Hermite1 D inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PhaseRetrieval/DimdPoly/Internal/ExactModulusRecovery.lean#L2706-L2759
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PhaseRetrieval/DimdPoly/Internal/ExactModulusRecovery.lean#L2706-L2759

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

theorem DimdPolyLEAN.realHermiteTensorRep_inner_of_realHermite1D_inner
    {d : Nat} (alpha beta : Idx d)
    (hinner1 : ∀ n m : Nat,
      (∫ t : ℝ, realHermite1D m t * star (realHermite1D n t)) =
        if n = m then (1 : ℂ) else 0) :
    (∫ x : RealVec d,
      realHermiteTensorRep beta x * star (realHermiteTensorRep alpha x)) =
      if alpha = beta then (1 : ℂ) else 0 := by sorry
