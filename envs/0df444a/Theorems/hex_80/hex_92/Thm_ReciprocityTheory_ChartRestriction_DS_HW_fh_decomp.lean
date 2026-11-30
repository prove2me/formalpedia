-- Prove2me | Theorems.hex_80.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fh_decomp
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.fh_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:28:21.756213+00:00
-- url     : https://prove2.me/theorems/8092ae17-eba4-5685-ba7e-0fa4a8f0e6c7
-- title:
--   HW: fh decomp
-- statement:
--   The HW construction uses the fh decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/FromHCB.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/FromHCB.lean#L20-L39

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

theorem ReciprocityTheory.ChartRestriction.DS.HW.fh_decomp (Z : Matrix (Fin k) (Fin k) ℂ) : ∃ Z₁ Z₂ : Matrix (Fin k) (Fin k) ℂ,
    inK (fun _ : Fin k => true) Z₁ ∧ inK (fun _ : Fin k => true) Z₂ ∧ Z = Z₁ + Complex.I • Z₂ := by sorry
