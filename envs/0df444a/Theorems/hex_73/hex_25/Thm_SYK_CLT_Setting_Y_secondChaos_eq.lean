-- Prove2me | Theorems.hex_73.hex_25.Thm_SYK_CLT_Setting_Y_secondChaos_eq
-- name    : SYK.CLT.Setting.Y_secondChaos_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:57.620782+00:00
-- url     : https://prove2.me/theorems/7325fc99-803e-5f56-8220-2ccc515e26f7
-- title:
--   Setting: Y second Chaos eq
-- statement:
--   `prop:exact-second-chaos`, with symmetry and derivative exchange proved for
--   the finite model. The equality is in Gaussian `L²`, for every real `β`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/SecondChaos.lean#L193-L199
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/SecondChaos.lean#L193-L199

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

theorem SYK.CLT.Setting.Y_secondChaos_eq {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    hermiteDegreeProjection 2 (S.YGaussianLp β n) =
      (β * deriv (fun b => Real.log (S.meanZ b n)) β /
        (2 * (Nat.choose (S.N n) q : ℝ))) •
        ∑ I : InteractionIndex (S.N n) q, hermiteLp (Pi.single I 2) := by sorry
