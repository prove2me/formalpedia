-- Prove2me | Theorems.hex_82.hex_22.Thm_PositivityTheory_RgHe3_KIrreducibleExistence_khw_proj
-- name    : PositivityTheory.RgHe3.KIrreducibleExistence.khw_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:31.580126+00:00
-- url     : https://prove2.me/theorems/82224081-164b-50c0-ba20-1529dde7675b
-- title:
--   KIrreducible Existence: khw proj
-- statement:
--   The KIrreducible Existence construction uses the khw proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/IrreducibleKTypes/KIrreducibleExistenceHolds.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/IrreducibleKTypes/KIrreducibleExistenceHolds.lean#L18-L22

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_95.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IrreducibleKTypes_KIrreducibleExistenceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.KIrreducibleExistence
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M}

theorem PositivityTheory.RgHe3.KIrreducibleExistence.khw_proj (hU : IsKUnitary ε E) {S : Submodule ℂ M} [S.HasOrthogonalProjection] (hS : IsKStableSub ε E S)
    {L : Fin n → ℝ} {w : M} (hw : IsKHWVec ε E L w) : IsKHWVec ε E L (S.starProjection w) := by sorry
