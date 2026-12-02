-- Prove2me | Theorems.hex_b1.hex_dc.Thm_UnitaryProducts_PaperProof_walk_uniform_coefficient_limits
-- name    : UnitaryProducts.PaperProof.walk_uniform_coefficient_limits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:46.720984+00:00
-- url     : https://prove2.me/theorems/b1dc5d75-f6cb-5578-a885-08a1c301d73c
-- title:
--   Paper Proof: walk uniform coefficient limits
-- statement:
--   The first two coefficient limits and the sum of the three quadratic contributions
--   in the final paragraph of the walk comparison. The coefficient limits accompany
--   the finite-time inequality.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConstants.lean#L170-L221
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConstants.lean#L170-L221

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.walk_uniform_coefficient_limits :
    Tendsto (fun θ ↦ walkJRSFirst (2 * π - θ) * θ ^ 2) (𝓝[>] 0) (𝓝 2) ∧
    Tendsto (fun θ ↦ walkUniformSecond (2 * π - θ) * θ ^ 2) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun θ ↦ walkUniformSquare (2 * π - θ) * θ ^ 3) (𝓝[>] 0)
      (𝓝 (4 + π / 2)) := by sorry
