-- Prove2me | Theorems.hex_4e.hex_bf.Thm_ReciprocityTheory_AnForm_P_zMat_apply
-- name    : ReciprocityTheory.AnForm.P.zMat_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:52:22.44627+00:00
-- url     : https://prove2.me/theorems/4ebfb55f-45f6-4bb8-a59c-347327167a47
-- title:
--   P: z Mat apply
-- statement:
--   The P construction uses the z Mat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/HomDensB.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/HomDensB.lean#L30-L44

import Definitions.hex_2a.hex_f3.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDensA
import Definitions.hex_17.hex_04.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDensB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Polynomial Matrix
noncomputable section

theorem ReciprocityTheory.AnForm.P.zMat_apply (N : ℕ) (z : Pairs N → ℂ) (i j : Fin N) :
    zMat N z i j = if h : j < i then z ⟨(j, i), h⟩ else 0 := by sorry
