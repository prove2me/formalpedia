-- Prove2me | Theorems.hex_d1.hex_fc.Thm_ReciprocityTheory_L2DbarEstimates_F_two_form_weighted_add_le
-- name    : ReciprocityTheory.L2DbarEstimates.F.two_form_weighted_add_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T10:57:21.847409+00:00
-- url     : https://prove2.me/theorems/d1fcad82-c007-4a99-aa44-e9fc538616c4
-- title:
--   F: two form weighted add le
-- statement:
--   The F construction uses the two form weighted add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Localization/Cutoff.lean#L43-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Localization/Cutoff.lean#L43-L69

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_50.hex_72.Def_ReciprocityTheory_L2DbarEstimates_Localization_CutoffA
import Definitions.hex_c2.hex_0b.Def_ReciprocityTheory_L2DbarEstimates_Localization_Cutoff
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.F.two_form_weighted_add_le (n : ℕ) (a b : Fin n → Fin n → ℂ) (X : ℝ) (hX : 0 ≤ X) :
    ENNReal.ofReal (sq2 n (a + b) * X) ≤
      2 * ENNReal.ofReal (sq2 n a * X) + 2 * ENNReal.ofReal (sq2 n b * X) := by sorry
