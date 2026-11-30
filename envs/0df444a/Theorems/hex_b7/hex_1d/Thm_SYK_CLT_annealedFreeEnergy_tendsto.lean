-- Prove2me | Theorems.hex_b7.hex_1d.Thm_SYK_CLT_annealedFreeEnergy_tendsto
-- name    : SYK.CLT.annealedFreeEnergy_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:52.348001+00:00
-- url     : https://prove2.me/theorems/b71d1d43-f0e8-5377-83ee-aad2be33973e
-- title:
--   CLT: annealed Free Energy tendsto
-- statement:
--   Annealed pressure convergence follows from the permitted input.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L280-L283
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L280-L283

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
open SYK SYK.CLT
attribute [instance] Setting.fintype Setting.decidableEq Setting.nonempty

theorem SYK.CLT.annealedFreeEnergy_tendsto {q : ℕ} {S : Setting q}
    (hFE : AnnealedInput q S) (β : ℝ) :
    Tendsto (S.annealedFreeEnergy β) atTop (𝓝 (hFE.ℓ β)) := by sorry
