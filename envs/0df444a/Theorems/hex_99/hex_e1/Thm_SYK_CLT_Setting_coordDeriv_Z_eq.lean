-- Prove2me | Theorems.hex_99.hex_e1.Thm_SYK_CLT_Setting_coordDeriv_Z_eq
-- name    : SYK.CLT.Setting.coordDeriv_Z_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:49.537931+00:00
-- url     : https://prove2.me/theorems/99e11b9a-91e2-5e73-b278-47dc9690a6d1
-- title:
--   Setting: coord Deriv Z eq
-- statement:
--   The coordinate derivative on the product space equals the disorder derivative
--   in direction e_I.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L226-L236
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L226-L236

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

theorem SYK.CLT.Setting.coordDeriv_Z_eq {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (I : InteractionIndex (S.N n) q) (g : InteractionIndex (S.N n) q → ℝ) :
    coordDeriv I (fun x => S.Z β n (WithLp.toLp 2 x)) g =
      fderiv ℝ (S.Z β n) (WithLp.toLp 2 g) (PiLp.single 2 I 1) := by sorry
