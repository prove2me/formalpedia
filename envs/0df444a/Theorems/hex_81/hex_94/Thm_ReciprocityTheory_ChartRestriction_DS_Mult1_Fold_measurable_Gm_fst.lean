-- Prove2me | Theorems.hex_81.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_measurable_Gm_fst
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.Fold.measurable_Gm_fst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:25:06.439711+00:00
-- url     : https://prove2.me/theorems/81947214-e991-5361-ae87-9f2cb514f220
-- title:
--   Fold: measurable Gm fst
-- statement:
--   The Fold construction uses the measurable Gm fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MeasurableBetGm.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MeasurableBetGm.lean#L66-L68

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.Fold.measurable_Gm_fst (x : Mt k r) : Measurable (fun p : Mt k r × Mt k r => Gm p x) := by sorry
