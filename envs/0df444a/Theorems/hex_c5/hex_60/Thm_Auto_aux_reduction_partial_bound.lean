-- Prove2me | Theorems.hex_c5.hex_60.Thm_Auto_aux_reduction_partial_bound
-- name    : Auto.aux_reduction_partial_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:03.230723+00:00
-- url     : https://prove2.me/theorems/c560d0df-e894-58c6-9c94-3adab3214817
-- title:
--   Auto: aux reduction partial bound
-- statement:
--   The uniform finite-prefix estimate needed to pass from the Gaussian
--   majorant to the original reduction kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L7060-L7184
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L7060-L7184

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

theorem Auto.aux_reduction_partial_bound {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h) (N : ℕ) :
    kernelSequenceSeminorm n 2 (by omega) hn
      (fun j => tensorSquareExtension 2 (by omega) (Fin.last 1)
        (fun x => ∑ r ∈ Finset.range N, aux_reductionGaussianTerm D h w r j x)
        (reductionSigma D h j)) ≤
      ENNReal.ofReal (C_increaseDataReduction * Real.rpow 2 (-((h : ℝ) / 4))) := by sorry
