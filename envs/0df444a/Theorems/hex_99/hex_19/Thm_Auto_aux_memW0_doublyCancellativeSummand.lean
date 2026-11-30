-- Prove2me | Theorems.hex_99.hex_19.Thm_Auto_aux_memW0_doublyCancellativeSummand
-- name    : Auto.aux_memW0_doublyCancellativeSummand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:41.316146+00:00
-- url     : https://prove2.me/theorems/9919ab8f-be54-5d5e-8a62-161eebb4ff0f
-- title:
--   Auto: aux mem W0 doubly Cancellative Summand
-- statement:
--   Auxiliary `W₀` closure for one doubly-cancellative summand.  It realizes the
--   two scalar integrations as two successive final-coordinate convolutions.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7347-L7375
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7347-L7375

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

theorem Auto.aux_memW0_doublyCancellativeSummand (k : ℕ) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (fun u : RealVector k × ℝ => ∫ r : ℝ, ∫ s : ℝ,
      rho (u.1, u.2 - r - s) * phi r * phi s) := by sorry
