-- Prove2me | Theorems.hex_99.hex_80.Thm_GlobalTheory_taylorPts_const
-- name    : GlobalTheory.taylorPts_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:22:01.245557+00:00
-- url     : https://prove2.me/theorems/99802e66-a671-5bf1-a600-0fe03d4b7121
-- title:
--   Global Theory: taylor Pts const
-- statement:
--   The Global Theory construction uses the taylor Pts const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ConstantCoeffDpolyOfAdditiveTaylorPts.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ConstantCoeffDpolyOfAdditiveTaylorPts.lean#L120-L121

import Mathlib
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory
variable {m n d d' : ℕ}

theorem GlobalTheory.taylorPts_const (c : ℂ) :
    taylorPts n (fun _ : Fin n → Fin d → ℂ => c) = C c := by sorry
