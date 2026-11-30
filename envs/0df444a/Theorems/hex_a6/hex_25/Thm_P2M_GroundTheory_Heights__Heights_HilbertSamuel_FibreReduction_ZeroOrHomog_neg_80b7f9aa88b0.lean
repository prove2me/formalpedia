-- Prove2me | Theorems.hex_a6.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_neg_80b7f9aa88b0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_neg_80b7f9aa88b0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:27:36.309048+00:00
-- url     : https://prove2.me/theorems/a625fe45-810b-59dc-99d7-7d506e7001a0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction Zero Or Homog neg 80b7f9aa88b0: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction Zero Or Homog neg 80b7f9aa88b0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction Zero Or Homog neg 80b7f9aa88b0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction Zero Or Homog neg 80b7f9aa88b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L229-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L229-L234

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (p : ℕ)
variable {y p}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_neg_80b7f9aa88b0 {c : K → ℤ} {F : MRingOver ℤ ι} (hF : ZeroOrHomog c F) : ZeroOrHomog c (-F) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«ZeroOrHomog».«neg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_neg_80b7f9aa88b0
