-- Prove2me | Theorems.hex_aa.hex_71.Thm_Auto_aux_reduction_per_term_bound
-- name    : Auto.aux_reduction_per_term_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:20.108031+00:00
-- url     : https://prove2.me/theorems/aa71754b-2400-4385-9a2d-c06c14e5346a
-- title:
--   Auto: aux reduction per term bound
-- statement:
--   The positive-terms bound for one enumerated Gaussian-majorant term.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6922-L7054
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6922-L7054

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_per_term_bound {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h) (N : ℕ) :
    kernelSequenceSeminorm n 2 (by omega) hn
      (fun j => tensorSquareExtension 2 (by omega) (Fin.last 1)
        (aux_reductionGaussianTerm D h w N j) (reductionSigma D h j)) ≤
      ENNReal.ofReal
        (C_inductPositiveTermsTheorem * C_increaseDataGaussianExpansion *
          C_increaseDataBracketDominationCard * 16 *
          Real.rpow 2 (-((h : ℝ) / 3)) *
          (gaussianExpansionWeight (aux_reductionFinTwoNatEnum N) *
            Real.rpow ((h : ℝ) + 1 + ((aux_reductionFinTwoNatEnum N) 0 : ℝ) +
              ((aux_reductionFinTwoNatEnum N) 1 : ℝ))
              (2 - (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1)))) := by sorry
