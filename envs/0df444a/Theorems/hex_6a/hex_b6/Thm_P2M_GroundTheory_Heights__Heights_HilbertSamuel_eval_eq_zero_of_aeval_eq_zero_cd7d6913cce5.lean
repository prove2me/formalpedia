-- Prove2me | Theorems.hex_6a.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_eval_eq_zero_of_aeval_eq_zero_cd7d6913cce5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_eval_eq_zero_of_aeval_eq_zero_cd7d6913cce5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:36.420131+00:00
-- url     : https://prove2.me/theorems/6ab60b4f-60af-5ab0-b80c-425dffeeb890
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel eval eq zero of aeval eq zero cd7d6913cce5: P2 M Ground Theory Heights  Heights Hilbert Samuel eval eq zero of aeval eq zero cd7d6913cce5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel eval eq zero of aeval eq zero cd7d6913cce5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel eval eq zero of aeval eq zero cd7d6913cce5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L44-L50

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_eval_eq_zero_of_aeval_eq_zero_cd7d6913cce5 {y : (Σ k, ι k) → Ω} {h : MRing ι} {d : K → ℕ}
    (hh : IsMultiHomog h d) (h0 : aeval y h = 0) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) :
    eval z (map (Int.castRingHom ℂ) h) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«eval_eq_zero_of_aeval_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_eval_eq_zero_of_aeval_eq_zero_cd7d6913cce5
