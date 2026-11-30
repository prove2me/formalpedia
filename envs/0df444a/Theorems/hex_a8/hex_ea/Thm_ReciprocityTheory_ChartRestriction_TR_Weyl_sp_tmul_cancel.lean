-- Prove2me | Theorems.hex_a8.hex_ea.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_tmul_cancel
-- name    : ReciprocityTheory.ChartRestriction.TR.Weyl.sp_tmul_cancel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:35:17.599062+00:00
-- url     : https://prove2.me/theorems/a8ea9b46-1182-565b-8d1d-2b4f25acbe71
-- title:
--   Weyl: sp tmul cancel
-- statement:
--   The Weyl construction uses the sp tmul cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SplitC.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SplitC.lean#L31-L35

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Definitions.hex_de.hex_39.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset TensorProduct
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW

theorem ReciprocityTheory.ChartRestriction.TR.Weyl.sp_tmul_cancel {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [AddCommGroup N]
    [Module ℂ N] {w : E} (hw : ‖w‖ = 1) {y z : N} (h : w ⊗ₜ[ℂ] y = w ⊗ₜ[ℂ] z) : y = z := by sorry
