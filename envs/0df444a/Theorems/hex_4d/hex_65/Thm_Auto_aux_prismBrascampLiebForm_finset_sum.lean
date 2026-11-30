-- Prove2me | Theorems.hex_4d.hex_65.Thm_Auto_aux_prismBrascampLiebForm_finset_sum
-- name    : Auto.aux_prismBrascampLiebForm_finset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:01:10.239035+00:00
-- url     : https://prove2.me/theorems/4d6523c7-e400-544d-88d2-a0360b285d58
-- title:
--   Auto: aux prism Brascamp Lieb Form finset sum
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It gives the finite-sum linearity of the prism
--   Brascamp--Lieb form needed to apply monotonicity term by term.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2776-L2815
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2776-L2815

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

theorem Auto.aux_prismBrascampLiebForm_finset_sum
    (n l J : ℕ) (hl : 1 ≤ l) (hln : l ≤ n)
    (K : Fin J → KKernel l) (hK : ∀ j, MemW0 (K j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismBrascampLiebForm n l hl hln (fun u => ∑ j, K j u) (fun i x => F i x) =
      ∑ j, prismBrascampLiebForm n l hl hln (K j) (fun i x => F i x) := by sorry
