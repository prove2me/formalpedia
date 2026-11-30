-- Prove2me | Theorems.hex_77.hex_01.Thm_SYK_CLT_Setting_integral_Y_mul_sq_sub_one_eq
-- name    : SYK.CLT.Setting.integral_Y_mul_sq_sub_one_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:55.400129+00:00
-- url     : https://prove2.me/theorems/77011408-c856-5f83-bdff-4ce638d58906
-- title:
--   Setting: integral Y mul sq sub one eq
-- statement:
--   Interaction-index independence of the diagonal second-chaos coefficient.
--   This supplies the symmetry used in the proof of `prop:exact-second-chaos`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L107-L116
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L107-L116

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.integral_Y_mul_sq_sub_one_eq {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (I J : InteractionIndex (S.N n) q) :
    (∫ g : InteractionIndex (S.N n) q → ℝ,
      S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
        ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
    ∫ g : InteractionIndex (S.N n) q → ℝ,
      S.Y β n (WithLp.toLp 2 g) * (g J ^ 2 - 1)
        ∂gaussianCouplings (InteractionIndex (S.N n) q) := by sorry
