-- Prove2me | Theorems.hex_4d.hex_16.Thm_SYK_CLT_Setting_Y_zeroChaos
-- name    : SYK.CLT.Setting.Y_zeroChaos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:03.171339+00:00
-- url     : https://prove2.me/theorems/4d16eec4-6bae-559d-b935-98536ae829a3
-- title:
--   Setting: Y zero Chaos
-- statement:
--   The Setting construction uses the Y zero Chaos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/ZeroChaos.lean#L55-L63
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/ZeroChaos.lean#L55-L63

module
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.Y_zeroChaos {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    hermiteDegreeProjection 0 (S.YGaussianLp β n) =
      Lp.const 2 (gaussianCouplings (InteractionIndex (S.N n) q)) (1 : ℝ) := by sorry
