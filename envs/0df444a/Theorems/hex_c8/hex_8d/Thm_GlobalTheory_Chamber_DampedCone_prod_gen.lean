-- Prove2me | Theorems.hex_c8.hex_8d.Thm_GlobalTheory_Chamber_DampedCone_prod_gen
-- name    : GlobalTheory.Chamber.DampedCone.prod_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:32.362606+00:00
-- url     : https://prove2.me/theorems/c88d79b6-4e9e-4358-b43b-337132ba7fbc
-- title:
--   Damped Cone: prod gen
-- statement:
--   The Damped Cone construction uses the prod gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L311-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L311-L314

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
variable {P S R : Finset (SV k)}

theorem GlobalTheory.Chamber.DampedCone.prod_gen (φ : A0 k → ℂ) : ∏ i, -φ (gen P S R i) =
    ((-1) ^ (P \ S).card * ∏ u ∈ P \ S, φ (wt S u)) * ((-1) ^ (S \ R).card * ∏ u ∈ S \ R, φ (rt S u)) := by sorry
