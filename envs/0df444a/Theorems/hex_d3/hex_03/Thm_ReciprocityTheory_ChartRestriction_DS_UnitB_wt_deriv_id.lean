-- Prove2me | Theorems.hex_d3.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_wt_deriv_id
-- name    : ReciprocityTheory.ChartRestriction.DS.UnitB.wt_deriv_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:56:10.101129+00:00
-- url     : https://prove2.me/theorems/d303d4c0-ee39-57ee-aaca-1e62441b48e3
-- title:
--   Unit B: wt deriv id
-- statement:
--   The Unit B construction uses the wt deriv id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeC.lean#L82-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeC.lean#L82-L96

import Definitions.hex_5b.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeB
import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitB
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.UnitB.wt_deriv_id (dual : Bool) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (ξ : Fin n)
    (Y : Matrix (Fin n) (Fin n) ℂ) (I : Fin n → ℂ) :
    ∑ c, wt dual ε ξ (Y * X) c * I c =
      ∑ c, wt dual ε ξ Y c * cond dual (-∑ a, X a c * I a) (∑ b, X c b * I b) := by sorry
