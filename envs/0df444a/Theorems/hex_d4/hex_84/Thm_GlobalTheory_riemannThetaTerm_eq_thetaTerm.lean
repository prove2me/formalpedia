-- Prove2me | Theorems.hex_d4.hex_84.Thm_GlobalTheory_riemannThetaTerm_eq_thetaTerm
-- name    : GlobalTheory.riemannThetaTerm_eq_thetaTerm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T23:16:12.209001+00:00
-- url     : https://prove2.me/theorems/d484ab0c-9d4a-47c0-aedb-6b660f0a520d
-- title:
--   Global Theory: riemann Theta Term eq theta Term
-- statement:
--   The Global Theory construction uses the riemann Theta Term eq theta Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsEventuallyNormRiemannThetaTermLe.lean#L217-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsEventuallyNormRiemannThetaTermLe.lean#L217-L218

import Mathlib
import Definitions.hex_e6.hex_e9.Def_ReciprocityTheory_ThetaQuasiPeriods_PeriodLattice
import Definitions.hex_69.hex_88.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsEventuallyNormRiemannThetaTermLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix Filter Topology MeasureTheory
open scoped Real
noncomputable section
open GlobalTheory
variable {ι κ : Type*}
variable [Fintype ι] [Fintype κ]

theorem GlobalTheory.riemannThetaTerm_eq_thetaTerm (a b : ι → ℝ) (Ω : Matrix ι ι ℂ) (v : ι → ℂ) (n : ι → ℤ) :
    riemannThetaTerm a b Ω v n = ReciprocityTheory.PTheta.thetaTerm a b v Ω n := by sorry
