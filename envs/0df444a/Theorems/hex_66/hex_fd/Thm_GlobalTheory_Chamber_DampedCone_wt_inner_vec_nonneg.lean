-- Prove2me | Theorems.hex_66.hex_fd.Thm_GlobalTheory_Chamber_DampedCone_wt_inner_vec_nonneg
-- name    : GlobalTheory.Chamber.DampedCone.wt_inner_vec_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:57.531933+00:00
-- url     : https://prove2.me/theorems/66fd41bc-5fe2-48b1-91d3-e38b01f941e9
-- title:
--   Damped Cone: wt inner vec nonneg
-- statement:
--   The Damped Cone construction uses the wt inner vec nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L148-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L148-L194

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

theorem GlobalTheory.Chamber.DampedCone.wt_inner_vec_nonneg {P Q : Finset (SV k)} (h : IsPar P) (e : Q ⊆ P) {u v : SV k} (hu : u ∈ P) (hv : v ∈ P) :
    0 ≤ ⟪wt Q u, vec v⟫_ℝ := by sorry
