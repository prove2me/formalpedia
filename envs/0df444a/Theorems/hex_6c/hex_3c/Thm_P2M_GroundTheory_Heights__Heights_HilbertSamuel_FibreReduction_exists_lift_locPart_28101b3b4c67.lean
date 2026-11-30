-- Prove2me | Theorems.hex_6c.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_exists_lift_locPart_28101b3b4c67
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_exists_lift_locPart_28101b3b4c67
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:19:28.197548+00:00
-- url     : https://prove2.me/theorems/6c3c1d9a-77a5-53ec-bdab-ed16407ac763
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction exists lift loc Part 28101b3b4c67: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction exists lift loc Part 28101b3b4c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction exists lift loc Part 28101b3b4c67 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction exists lift loc Part 28101b3b4c67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L186-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L186-L209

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_exists_lift_locPart_28101b3b4c67 [Fact p.Prime] (I : ∀ k, Finset (ι k)) (a : K → ℤ)
    {x : LocalizedModule (KH.cellMon (ZMod p) I) (MRingOver (ZMod p) ι ⧸ GenOnFibres.idealOver y (ZMod p))}
    (hx : x ∈ KH.locPart ι (KH.quotPart (ZMod p) (GenOnFibres.idealOver y (ZMod p))) (KH.cellMon (ZMod p) I) a) :
    ∃ x' ∈ KH.locPart ι (KH.quotPart ℤ (GenOnFibres.idealOver y ℤ)) (KH.cellMon ℤ I) a, redLoc y p I x' = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«exists_lift_locPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_exists_lift_locPart_28101b3b4c67
