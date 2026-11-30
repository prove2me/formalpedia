-- Prove2me | Theorems.hex_db.hex_38.Thm_GlobalTheory_LKRes_Model_inv_p_not_mem_intKQ
-- name    : GlobalTheory.LKRes.Model.inv_p_not_mem_intKQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:34:33.091131+00:00
-- url     : https://prove2.me/theorems/db389e9f-fbad-59f5-b358-7931edde690f
-- title:
--   Model: inv p not mem int KQ
-- statement:
--   The Model construction uses the inv p not mem int KQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MapInclKMemTwCentResOne.lean#L71-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MapInclKMemTwCentResOne.lean#L71-L84

import Mathlib
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.Model
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem GlobalTheory.LKRes.Model.inv_p_not_mem_intKQ (r : ℕ) : inclK p K r (p : K)⁻¹ ∉ intKQ p K r := by sorry
