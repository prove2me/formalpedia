-- Prove2me | Theorems.hex_90.hex_84.Thm_ReciprocityTheory_AnForm_M_holoMap_id
-- name    : ReciprocityTheory.AnForm.M.holoMap_id
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:34.210032+00:00
-- url     : https://prove2.me/theorems/9084da0e-5be0-585d-9c27-d61b379c1f76
-- title:
--   M: holo Map id
-- statement:
--   The M construction uses the holo Map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/DegreeInhab.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/DegreeInhab.lean#L9-L10

import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open FinHolAtlas
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem ReciprocityTheory.AnForm.M.holoMap_id (A : FinHolAtlas e X) : HoloMap A A id := by sorry
