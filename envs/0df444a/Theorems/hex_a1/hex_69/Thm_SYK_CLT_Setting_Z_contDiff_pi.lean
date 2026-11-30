-- Prove2me | Theorems.hex_a1.hex_69.Thm_SYK_CLT_Setting_Z_contDiff_pi
-- name    : SYK.CLT.Setting.Z_contDiff_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:35.051384+00:00
-- url     : https://prove2.me/theorems/a169b261-bab2-540c-b26f-5e3445959721
-- title:
--   Setting: Z cont Diff pi
-- statement:
--   The partition function is smooth on the product coordinate space.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L219-L222
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L219-L222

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

theorem SYK.CLT.Setting.Z_contDiff_pi {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (fun g : InteractionIndex (S.N n) q → ℝ => S.Z β n (WithLp.toLp 2 g)) := by sorry
