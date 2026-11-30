-- Prove2me | Theorems.hex_af.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_IsPolyN_norm
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.IsPolyN.norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:30:22.955358+00:00
-- url     : https://prove2.me/theorems/af00211e-b145-48a0-b4c9-7ee8570eb158
-- title:
--   Is Poly N: norm
-- statement:
--   The Is Poly N construction uses the norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L74-L80

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.IsPolyN.norm {F : ℂ → X} {N : ℕ} (hF : IsPolyN F N) :
    ∃ c : ℕ → X, (∀ k, N ≤ k → c k = 0) ∧ ∀ x, F x = ∑ k ∈ range N, x ^ k • c k := by sorry
