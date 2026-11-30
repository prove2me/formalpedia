-- Prove2me | Theorems.hex_a3.hex_a0.Thm_Auto_aux_memW0_singlyCancellativeLiftSummand
-- name    : Auto.aux_memW0_singlyCancellativeLiftSummand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:21.399801+00:00
-- url     : https://prove2.me/theorems/a3a03c54-ba98-5fc5-8a08-50630655cce6
-- title:
--   Auto: aux mem W0 singly Cancellative Lift Summand
-- statement:
--   Auxiliary `W₀` closure for one lifted singly-cancellative summand.  The proof
--   uses the preceding affine equivalence to reduce it to a fibre integral of the
--   tensor product $|\rho|\otimes\phi\otimes\phi$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6144-L6177
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6144-L6177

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

theorem Auto.aux_memW0_singlyCancellativeLiftSummand (k : ℕ) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (fun u : RealVector (k + 1) × ℝ => ∫ q : ℝ,
      |rho (fun i => u.1 i.castSucc, u.2 - q)| *
        phi (u.1 (Fin.last k) + q) * phi q) := by sorry
