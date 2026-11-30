-- Prove2me | Theorems.hex_58.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_quotPart_normal_dc02641d4570
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_quotPart_normal_dc02641d4570
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:20:03.861069+00:00
-- url     : https://prove2.me/theorems/58d2036e-2ace-5e60-91b5-7102c4157912
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction quot Part normal dc02641d4570: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction quot Part normal dc02641d4570
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction quot Part normal dc02641d4570 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction quot Part normal dc02641d4570 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L251-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L251-L261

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
variable (y)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_quotPart_normal_dc02641d4570 {c : K → ℤ} {m : MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ}
    (hm : m ∈ KH.quotPart ℤ (GenOnFibres.idealOver y ℤ) c) :
    ∃ F, ZeroOrHomog c F ∧ m = Ideal.Quotient.mk _ F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«quotPart_normal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_quotPart_normal_dc02641d4570
