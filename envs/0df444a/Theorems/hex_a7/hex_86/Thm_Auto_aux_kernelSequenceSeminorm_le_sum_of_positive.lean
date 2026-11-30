-- Prove2me | Theorems.hex_a7.hex_86.Thm_Auto_aux_kernelSequenceSeminorm_le_sum_of_positive
-- name    : Auto.aux_kernelSequenceSeminorm_le_sum_of_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:54.873854+00:00
-- url     : https://prove2.me/theorems/a7868be6-852a-5d71-be79-adaf3b4f093a
-- title:
--   Auto: aux kernel Sequence Seminorm le sum of positive
-- statement:
--   Positivity lets one sandwich term be bounded by the finite sum of all sandwich terms.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2635-L2737
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2635-L2737

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.aux_kernelSequenceSeminorm_le_sum_of_positive {n : ℕ}
    (γ : GeometricParameters n) (X : DoubleSequence γ.k) (hX : MemDoubleSequence γ.k X)
    (hfactor : ∀ i j, ∃ f : ℝ → ℝ, MemW0 f ∧
      ∀ u v, X i j (u, v) = f u * f v) (i : Fin γ.k) :
    kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n (sandwichKernel γ X i) ≤
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
        (fun j y => ∑ q, sandwichKernel γ X q j y) := by sorry
