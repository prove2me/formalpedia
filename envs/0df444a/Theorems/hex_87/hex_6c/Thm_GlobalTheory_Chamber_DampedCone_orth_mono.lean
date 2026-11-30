-- Prove2me | Theorems.hex_87.hex_6c.Thm_GlobalTheory_Chamber_DampedCone_orth_mono
-- name    : GlobalTheory.Chamber.DampedCone.orth_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:01:58.473473+00:00
-- url     : https://prove2.me/theorems/876cb721-1e85-4ed2-b74c-1798cb3826a6
-- title:
--   Damped Cone: orth mono
-- statement:
--   The Damped Cone construction uses the orth mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L239-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L239-L239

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

theorem GlobalTheory.Chamber.DampedCone.orth_mono (e : R ⊆ S) : (aP S)ᗮ ≤ (aP R)ᗮ := by sorry
