-- Prove2me | Theorems.hex_90.hex_d3.Thm_Auto_aux_continuous_prismPoint_parameterized
-- name    : Auto.aux_continuous_prismPoint_parameterized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:47.085136+00:00
-- url     : https://prove2.me/theorems/90d3e966-ab02-53a3-a408-c36b2bd8421f
-- title:
--   Auto: aux continuous prism Point parameterized
-- statement:
--   Auxiliary continuity of a parameterized prism point.  It is used by
--   `aux_measurable_singlyCancellativeAProductFiber` for the A-side of
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5527-L5545
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5527-L5545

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

theorem Auto.aux_continuous_prismPoint_parameterized (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (h : Fin k → Fin 2)
    (i : Fin (n - k + 1)) :
    Continuous (fun p : (RealVector k × RealVector k) × RealVector (n - k + 1) =>
      prismPoint hk hkn p.1 p.2 h i) := by sorry
