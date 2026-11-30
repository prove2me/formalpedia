-- Prove2me | Theorems.hex_ad.hex_54.Thm_SYK_CLT_Setting_sum_integral_Z_mul_sq_sub_one
-- name    : SYK.CLT.Setting.sum_integral_Z_mul_sq_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:39.239612+00:00
-- url     : https://prove2.me/theorems/ad54a7a3-c749-5831-a793-59178cef2531
-- title:
--   Setting: sum integral Z mul sq sub one
-- statement:
--   The sum of the diagonal coefficients is the radial annealed derivative.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L314-L355
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L314-L355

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

theorem SYK.CLT.Setting.sum_integral_Z_mul_sq_sub_one {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    (∑ I : InteractionIndex (S.N n) q,
      ∫ g : InteractionIndex (S.N n) q → ℝ,
        S.Z β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
          ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
      β * deriv (fun b => S.meanZ b n) β := by sorry
