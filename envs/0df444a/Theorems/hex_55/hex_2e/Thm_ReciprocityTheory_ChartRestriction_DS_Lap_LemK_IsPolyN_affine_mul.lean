-- Prove2me | Theorems.hex_55.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_IsPolyN_affine_mul
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.IsPolyN.affine_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:30:24.412652+00:00
-- url     : https://prove2.me/theorems/552e51e3-0637-5cb7-9d24-818a65cb98d7
-- title:
--   Is Poly N: affine mul
-- statement:
--   The Is Poly N construction uses the affine mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L95-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L95-L106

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.IsPolyN.affine_mul {R : Type*} [Ring R] [Algebra ℂ R] {F : ℂ → R} {N : ℕ} (hF : IsPolyN F N)
    (A B : R) : IsPolyN (fun x => (A + x • B) * F x) (N + 1) := by sorry
