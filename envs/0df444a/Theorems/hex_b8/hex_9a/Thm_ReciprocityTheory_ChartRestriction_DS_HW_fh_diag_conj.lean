-- Prove2me | Theorems.hex_b8.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fh_diag_conj
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.fh_diag_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:28:19.872755+00:00
-- url     : https://prove2.me/theorems/b89a0aaa-7dce-5332-814a-3ad3fe143253
-- title:
--   HW: fh diag conj
-- statement:
--   The HW construction uses the fh diag conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/FromHCB.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/FromHCB.lean#L41-L50

import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a6.hex_08.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {k : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.HW.fh_diag_conj (d : Fin k → ℂ) (a b : Fin k) :
    Matrix.diagonal d * Matrix.single a b 1 * star (Matrix.diagonal d) =
      (d a * star (d b)) • Matrix.single a b 1 := by sorry
