-- Prove2me | Theorems.hex_db.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_pow_mul_le
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.Fold.pow_mul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:24:26.273096+00:00
-- url     : https://prove2.me/theorems/db1996b2-838d-5fb8-9bfa-672384e9bdf3
-- title:
--   Fold: pow mul le
-- statement:
--   The Fold construction uses the pow mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MeasurableBetGm.lean#L70-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MeasurableBetGm.lean#L70-L97

import Definitions.hex_7d.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CutFold
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.Fold.pow_mul_le (hGL : GNLower) {g x : Mat k r} (hg : g ∈ GV k r) (hx : x ∈ GV k r) {A : ℝ} (hA : 0 ≤ A) :
    gN (g * x) ^ (-A) ≤ gN x⁻¹ ^ A * gN g ^ (-A) := by sorry
