-- Prove2me | Theorems.hex_da.hex_07.Thm_SYK_CLT_Setting_Z_swap
-- name    : SYK.CLT.Setting.Z_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:54.191435+00:00
-- url     : https://prove2.me/theorems/da07ffe9-f72e-5051-a1d3-adf1c626a18c
-- title:
--   Setting: Z swap
-- statement:
--   Signed vertex transpositions preserve the normalized finite partition function.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L27-L45
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L27-L45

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

theorem SYK.CLT.Setting.Z_swap {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (i j : Fin (S.N n)) (hij : i ≠ j) :
    ∃ c : InteractionIndex (S.N n) q → ℝ,
      (∀ I, c I = 1 ∨ c I = -1) ∧
      ∀ g : InteractionIndex (S.N n) q → ℝ,
        S.Z β n (WithLp.toLp 2 fun I =>
          c I * g (MajoranaSystem.swapInteractionIndex i j I)) =
        S.Z β n (WithLp.toLp 2 g) := by sorry
