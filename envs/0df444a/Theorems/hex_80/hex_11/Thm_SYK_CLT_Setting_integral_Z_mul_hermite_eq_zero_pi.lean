-- Prove2me | Theorems.hex_80.hex_11.Thm_SYK_CLT_Setting_integral_Z_mul_hermite_eq_zero_pi
-- name    : SYK.CLT.Setting.integral_Z_mul_hermite_eq_zero_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:57.291461+00:00
-- url     : https://prove2.me/theorems/8011a8b1-09a2-501f-8c83-b7aa18f308c1
-- title:
--   Setting: integral Z mul hermite eq zero pi
-- statement:
--   The odd Hermite coefficients of the finite normalized partition function
--   vanish in the product Gaussian coordinates of `lem: parity rule lemma`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L154-L186
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L154-L186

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

theorem SYK.CLT.Setting.integral_Z_mul_hermite_eq_zero_pi {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (α : InteractionIndex (S.N n) q → ℕ)
    (hα : IsOddMultiIndex α) :
    (∫ g : InteractionIndex (S.N n) q → ℝ,
      S.Z β n (WithLp.toLp 2 g) * hermiteMulti α g
        ∂gaussianCouplings (InteractionIndex (S.N n) q)) = 0 := by sorry
