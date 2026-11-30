-- Prove2me | Theorems.hex_9b.hex_91.Thm_ReciprocityTheory_AnForm_A_integrable_scaled
-- name    : ReciprocityTheory.AnForm.A.integrable_scaled
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T00:19:55.084074+00:00
-- url     : https://prove2.me/theorems/9b910280-311e-4945-a747-51251b64b351
-- title:
--   A: integrable scaled
-- statement:
--   The A construction uses the integrable scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/PshMollA.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/PshMollA.lean#L50-L51

import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_f1.hex_57.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMollA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Convolution
noncomputable section
variable {D : ℕ}
variable (ρ : Mollifier D)

theorem ReciprocityTheory.AnForm.A.integrable_scaled {ε : ℝ} (hε : 0 < ε) : Integrable (ρ.scaled ε) := by sorry
