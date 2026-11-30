-- Prove2me | Theorems.hex_cf.hex_78.Thm_DimdPolyLEAN_ambiguity_eq_to_skappa_phase
-- name    : DimdPolyLEAN.ambiguity_eq_to_skappa_phase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:25:24.792835+00:00
-- url     : https://prove2.me/theorems/cf78b06f-3bb4-44c3-b622-0c3e2ea60ded
-- title:
--   Dimd Poly LEAN: ambiguity eq to skappa phase
-- statement:
--   The Dimd Poly LEAN construction uses the ambiguity eq to skappa phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PhaseRetrieval/DimdPoly/Internal/ExactModulusRecovery.lean#L6075-L6099
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PhaseRetrieval/DimdPoly/Internal/ExactModulusRecovery.lean#L6075-L6099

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

theorem DimdPolyLEAN.ambiguity_eq_to_skappa_phase
    {d : Nat} (hd : 0 < d) (kappa : MultiIndex d)
    {U V : Skappa d kappa}
    (hAmb : ∀ ξ,
      ambiguityRep (bKappa kappa U) (bKappa kappa U) ξ =
        ambiguityRep (bKappa kappa V) (bKappa kappa V) ξ) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ V = w • U := by sorry
