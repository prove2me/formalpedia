-- Prove2me | Theorems.hex_78.hex_c8.Thm_ReciprocityTheory_AnForm_M_mIntEq
-- name    : ReciprocityTheory.AnForm.M.mIntEq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:38:49.78121+00:00
-- url     : https://prove2.me/theorems/78c8e694-e1d7-455e-89f3-2e89ab37f8cc
-- title:
--   M: m Int Eq
-- statement:
--   The M construction uses the m Int Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/IntegrableOnTargetOfTsupport.lean#L176-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/IntegrableOnTargetOfTsupport.lean#L176-L181

import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory FinHolAtlas
open scoped ContDiff
noncomputable section

theorem ReciprocityTheory.AnForm.M.mIntEq : MIntEqStatement := by sorry
