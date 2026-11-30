-- Prove2me | Theorems.hex_a1.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_exists_lift_quotPart_5336937d9549
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_exists_lift_quotPart_5336937d9549
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:19:27.354899+00:00
-- url     : https://prove2.me/theorems/a109aeab-3160-55a4-b387-b98d24e89736
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction exists lift quot Part 5336937d9549: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction exists lift quot Part 5336937d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction exists lift quot Part 5336937d9549 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction exists lift quot Part 5336937d9549 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L166-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L166-L184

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_exists_lift_quotPart_5336937d9549 [Fact p.Prime] (c : K → ℤ)
    {m : MRingOver (ZMod p) ι ⧸ GenOnFibres.idealOver y (ZMod p)}
    (hm : m ∈ KH.quotPart (ZMod p) (GenOnFibres.idealOver y (ZMod p)) c) :
    ∃ m' ∈ KH.quotPart ℤ (GenOnFibres.idealOver y ℤ) c, redRing y p m' = m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«exists_lift_quotPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_exists_lift_quotPart_5336937d9549
