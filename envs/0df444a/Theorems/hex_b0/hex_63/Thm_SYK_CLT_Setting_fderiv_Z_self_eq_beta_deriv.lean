-- Prove2me | Theorems.hex_b0.hex_63.Thm_SYK_CLT_Setting_fderiv_Z_self_eq_beta_deriv
-- name    : SYK.CLT.Setting.fderiv_Z_self_eq_beta_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:24.641791+00:00
-- url     : https://prove2.me/theorems/b06305b0-2e02-55c5-b78b-e9837d886b7c
-- title:
--   Setting: fderiv Z self eq beta deriv
-- statement:
--   Euler's radial identity for the finite partition function.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L135-L146
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L135-L146

module
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.fderiv_Z_self_eq_beta_deriv {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q) :
    fderiv ℝ (S.Z β n) g g = β * deriv (fun b => S.Z b n g) β := by sorry
