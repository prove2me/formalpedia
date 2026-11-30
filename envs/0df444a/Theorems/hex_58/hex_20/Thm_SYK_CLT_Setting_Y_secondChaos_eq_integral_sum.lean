-- Prove2me | Theorems.hex_58.hex_20.Thm_SYK_CLT_Setting_Y_secondChaos_eq_integral_sum
-- name    : SYK.CLT.Setting.Y_secondChaos_eq_integral_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:44.282443+00:00
-- url     : https://prove2.me/theorems/5820b1e4-7394-59f5-b772-635b25546b69
-- title:
--   Setting: Y second Chaos eq integral sum
-- statement:
--   Exact finite-size second-chaos expansion before identifying the common
--   coefficient across interactions.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/SecondChaos.lean#L131-L139
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/SecondChaos.lean#L131-L139

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.Y_secondChaos_eq_integral_sum {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    hermiteDegreeProjection 2 (S.YGaussianLp β n) =
      ∑ I : InteractionIndex (S.N n) q,
        ((∫ g : InteractionIndex (S.N n) q → ℝ,
            S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
              ∂gaussianCouplings (InteractionIndex (S.N n) q)) / 2) •
          hermiteLp (Pi.single I 2) := by sorry
