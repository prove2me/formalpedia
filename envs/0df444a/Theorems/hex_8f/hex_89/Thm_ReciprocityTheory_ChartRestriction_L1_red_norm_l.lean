-- Prove2me | Theorems.hex_8f.hex_89.Thm_ReciprocityTheory_ChartRestriction_L1_red_norm_l
-- name    : ReciprocityTheory.ChartRestriction.L1.red_norm_l
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:00:02.889313+00:00
-- url     : https://prove2.me/theorems/8f89caa5-86a4-5a53-bcc8-a45f3c3eaa48
-- title:
--   L1: red norm l
-- statement:
--   The L1 construction uses the red norm l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedKur.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedKur.lean#L14-L14

import Mathlib
import Definitions.hex_89.hex_83.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedDefs
import Definitions.hex_7d.hex_9e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ExistsTeichmullerRepModPrime
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_5a.hex_07.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedKur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
variable (l : ℕ) [Fact l.Prime]

theorem ReciprocityTheory.ChartRestriction.L1.red_norm_l : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by sorry
