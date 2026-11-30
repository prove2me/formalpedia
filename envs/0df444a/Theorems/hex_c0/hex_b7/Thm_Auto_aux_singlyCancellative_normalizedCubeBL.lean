-- Prove2me | Theorems.hex_c0.hex_b7.Thm_Auto_aux_singlyCancellative_normalizedCubeBL
-- name    : Auto.aux_singlyCancellative_normalizedCubeBL
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:41.920892+00:00
-- url     : https://prove2.me/theorems/c0b7ef70-b29f-4728-8875-1d5becaaea4a
-- title:
--   Auto: aux singly Cancellative normalized Cube BL
-- statement:
--   The normalized cube-Brascamp--Lieb estimate for one slice kernel.  This is
--   the immediate B² estimate in Proposition
--   `Auto.singlyCancellativeKernel_memW0`, formalized by
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4230-L4258
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4230-L4258

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_singlyCancellative_normalizedCubeBL (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k < n) (rho : KKernel k) (hrho : MemW0 rho)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    |cubeBrascampLiebForm n k hk hkn.le (aux_singlyCancellativeSliceKernel k rho)
      (F ⟨k - 1, by omega⟩)| ≤
      (eLpNorm rho 1 volume).toReal := by sorry
