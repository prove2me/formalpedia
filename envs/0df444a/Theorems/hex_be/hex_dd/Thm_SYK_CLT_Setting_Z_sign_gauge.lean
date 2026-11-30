-- Prove2me | Theorems.hex_be.hex_dd.Thm_SYK_CLT_Setting_Z_sign_gauge
-- name    : SYK.CLT.Setting.Z_sign_gauge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:51.035129+00:00
-- url     : https://prove2.me/theorems/bedda973-c715-5acf-b1cd-47a0c66a42d4
-- title:
--   Setting: Z sign gauge
-- statement:
--   `lem: parity rule lemma` for the normalized, scaled finite model.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L119-L150
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L119-L150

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

theorem SYK.CLT.Setting.Z_sign_gauge {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (g : CouplingSpace (S.N n) q) (s : Fin (S.N n) → ℝ)
    (hs : ∀ x, s x = 1 ∨ s x = -1) :
    S.Z β n (WithLp.toLp 2 fun I => signCharacter s I * g I) = S.Z β n g := by sorry
