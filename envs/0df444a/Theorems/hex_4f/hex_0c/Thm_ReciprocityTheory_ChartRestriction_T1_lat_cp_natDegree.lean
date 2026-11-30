-- Prove2me | Theorems.hex_4f.hex_0c.Thm_ReciprocityTheory_ChartRestriction_T1_lat_cp_natDegree
-- name    : ReciprocityTheory.ChartRestriction.T1.lat_cp_natDegree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:33.532692+00:00
-- url     : https://prove2.me/theorems/4f0c852a-545e-452a-8bd5-ff0945924d14
-- title:
--   T1: lat cp nat Degree
-- statement:
--   The T1 construction uses the lat cp nat Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/Lattices/LatUnrCharA.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/Lattices/LatUnrCharA.lean#L44-L45

import Mathlib
import Definitions.hex_49.hex_83.Def_ReciprocityTheory_ReductiveGroups_Lattices_LatUnrCharA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.T1
open NumberField IsDedekindDomain Polynomial
variable {E : Type} [Field E] [NumberField E]

theorem ReciprocityTheory.ChartRestriction.T1.lat_cp_natDegree (θ : 𝓞 E) : (lat_cp θ).natDegree = Module.finrank ℚ E := by sorry
