-- Prove2me | Theorems.hex_6d.hex_12.Thm_GlobalTheory_Chamber_DampedCone_wt_mem
-- name    : GlobalTheory.Chamber.DampedCone.wt_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:01:56.86271+00:00
-- url     : https://prove2.me/theorems/6d127631-221a-4155-979e-8f259890ba45
-- title:
--   Damped Cone: wt mem
-- statement:
--   The Damped Cone construction uses the wt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L117-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L117-L118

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

theorem GlobalTheory.Chamber.DampedCone.wt_mem {P Q : Finset (SV k)} (e : Q ⊆ P) {u : SV k} (hu : u ∈ P) : wt Q u ∈ aP P := by sorry
