-- Prove2me | Theorems.hex_9a.hex_28.Thm_SYK_CLT_Setting_norm_traceExp_disorder
-- name    : SYK.CLT.Setting.norm_traceExp_disorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:37.428889+00:00
-- url     : https://prove2.me/theorems/9a28c249-459e-565a-aa87-65529c3798bc
-- title:
--   Setting: norm trace Exp disorder
-- statement:
--   The norm of the trace exponential equals the positive real partition function.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L71-L83
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L71-L83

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

theorem SYK.CLT.Setting.norm_traceExp_disorder {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (g : CouplingSpace (S.N n) q) :
    ‖MatrixAnalysis.traceExp ((-β) • S.disorderMatrix n g)‖ = S.Z β n g := by sorry
