-- Prove2me | Theorems.hex_5b.hex_2f.Thm_ReciprocityTheory_ChartRestriction_L1_twentySeven_mem_Kur
-- name    : ReciprocityTheory.ChartRestriction.L1.twentySeven_mem_Kur
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:53:33.633305+00:00
-- url     : https://prove2.me/theorems/5b2f628d-fe0a-4f7f-8ec7-0879c4f1ab20
-- title:
--   L1: twenty Seven mem Kur
-- statement:
--   The L1 construction uses the twenty Seven mem Kur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedModel.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedModel.lean#L36-L37

import Mathlib
import Definitions.hex_5a.hex_07.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedKur
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_b6.hex_19.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedModel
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

theorem ReciprocityTheory.ChartRestriction.L1.twentySeven_mem_Kur : (27 : ℂ_[l]) ∈ MaximalUnramifiedExtension l := by sorry
