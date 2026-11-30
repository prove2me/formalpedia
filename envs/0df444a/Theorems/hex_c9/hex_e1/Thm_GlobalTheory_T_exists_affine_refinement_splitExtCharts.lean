-- Prove2me | Theorems.hex_c9.hex_e1.Thm_GlobalTheory_T_exists_affine_refinement_splitExtCharts
-- name    : GlobalTheory.T.exists_affine_refinement_splitExtCharts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:23:17.085129+00:00
-- url     : https://prove2.me/theorems/c9e155a5-d6f5-5400-8440-5efb2915faa4
-- title:
--   T: exists affine refinement split Ext Charts
-- statement:
--   The T construction uses the exists affine refinement split Ext Charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsAffineRefinementSplitExtChartsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsAffineRefinementSplitExtChartsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_96.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineRefinementSplitExtCharts
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineRefinementSplitExtChartsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_affine_refinement_splitExtCharts : ∀ (S : Scheme.{0}) (E : SplitExt S) (Y : Scheme.{0}) (A : LB Y), A.IsLB → ∀ π : E.B.left ⟶ Y, ∃ N₀ : LB E.B.left, N₀.IsLB ∧ (∀ l, IsAffineOpen (N₀.U l)) ∧ (∀ l, ∃ j, N₀.U l ≤ E.chart j) ∧ Nonempty (ChartPull N₀ A π) := by sorry
