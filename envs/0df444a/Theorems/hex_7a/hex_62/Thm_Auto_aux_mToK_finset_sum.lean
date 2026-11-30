-- Prove2me | Theorems.hex_7a.hex_62.Thm_Auto_aux_mToK_finset_sum
-- name    : Auto.aux_mToK_finset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:58:11.181379+00:00
-- url     : https://prove2.me/theorems/7a62c3e0-9395-5dcd-af7d-5b2d2ca86ec5
-- title:
--   Auto: aux m To K finset sum
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It commutes the M-to-K map with the finite kernel
--   sum used in the Cauchy--Schwarz decomposition.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2679-L2688
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2679-L2688

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_mToK_finset_sum
    (k J : ℕ) (hk : 1 ≤ k) (M : Fin J → MKernel k)
    (hM : ∀ j, MemW0 (M j)) :
    mToK k hk (fun y => ∑ j, M j y) = fun z => ∑ j, mToK k hk (M j) z := by sorry
