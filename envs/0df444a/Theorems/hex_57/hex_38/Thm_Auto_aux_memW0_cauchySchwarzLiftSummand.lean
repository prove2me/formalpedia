-- Prove2me | Theorems.hex_57.hex_38.Thm_Auto_aux_memW0_cauchySchwarzLiftSummand
-- name    : Auto.aux_memW0_cauchySchwarzLiftSummand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:37:29.046165+00:00
-- url     : https://prove2.me/theorems/5738f77f-f14f-5252-aa2b-8b8c982671a8
-- title:
--   Auto: aux mem W0 cauchy Schwarz Lift Summand
-- statement:
--   Auxiliary `W₀` closure for one summand of the `M`-kernel Cauchy--Schwarz
--   lift.  It pulls back $|\rho|\otimes\phi^{\otimes 2}$ by the preceding
--   coordinate equivalence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L812-L841
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L812-L841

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

theorem Auto.aux_memW0_cauchySchwarzLiftSummand (k : ℕ) (rho : MKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (fun y : RealVector (k + 1) × RealVector (k + 1) =>
      |rho (fun i => y.1 i.castSucc, fun i => y.2 i.castSucc)| *
        tensorSquare phi (y.1 (Fin.last k), y.2 (Fin.last k))) := by sorry
