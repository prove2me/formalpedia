-- Prove2me | Theorems.hex_83.hex_4c.Thm_GlobalTheory_TauTwist_unitAt_kappa
-- name    : GlobalTheory.TauTwist.unitAt_kappa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:44:54.070718+00:00
-- url     : https://prove2.me/theorems/834c8f2f-3202-5751-8360-0d2ea283b35b
-- title:
--   Tau Twist: unit At kappa
-- statement:
--   The Tau Twist construction uses the unit At kappa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteNormalising.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteNormalising.lean#L123-L125

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
variable {n : ℕ} (hc : ∀ y, D.c y ^ n = 1)
include hc

theorem GlobalTheory.TauTwist.unitAt_kappa (a b : D.X) {y : (TK R).left} {J} (hJ : Good D.P.L y J) :
    unitAt (𝟙 (TK R).left) y (kappa hc a b) = val (D.tau (n • a) (n • b)) (𝟙 (TK R).left) y J := by sorry
