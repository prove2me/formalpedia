-- Prove2me | Theorems.hex_6a.hex_f5.Thm_GlobalTheory_ThetaRational_eq_zero_of_mul_eq_zero
-- name    : GlobalTheory.ThetaRational.eq_zero_of_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T21:05:57.539046+00:00
-- url     : https://prove2.me/theorems/6af5fec8-d883-4b69-aee2-984c6e15326f
-- title:
--   Theta Rational: eq zero of mul eq zero
-- statement:
--   The Theta Rational construction uses the eq zero of mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/IsIntegralAndRationalTheta.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/IsIntegralAndRationalTheta.lean#L41-L47

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_a0.hex_03.Def_ReciprocityTheory_ThetaQuasiPeriods_Change
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_14.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsIntegralAndRationalTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PTheta Complex Matrix Filter Topology
open scoped BigOperators Real ContDiff
open GlobalTheory GlobalTheory.ThetaRational
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
omit [FiniteDimensional ℂ W] [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem GlobalTheory.ThetaRational.eq_zero_of_mul_eq_zero {u v : E → ℂ} (hu : Continuous u) (hv : Differentiable ℂ v)
    (hu0 : u ≠ 0) (h : ∀ e, u e ≠ 0 → v e = 0) : v = 0 := by sorry
