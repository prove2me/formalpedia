-- Prove2me | Theorems.hex_74.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_aeval_congr_block_44c7aa9c7c39
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_aeval_congr_block_44c7aa9c7c39
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:11.072125+00:00
-- url     : https://prove2.me/theorems/744c06e0-4ae3-5feb-be6e-f4e2279fc09e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn aeval congr block 44c7aa9c7c39: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn aeval congr bl
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn aeval congr block 44c7aa9c7c39 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn aeval congr block 44c7aa9c7c39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L98-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L98-L111

import Mathlib
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_a4.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockPointNorm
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockPointNorm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_aeval_congr_block_44c7aa9c7c39 [DecidableEq K] {S : Type*} [CommRing S] [Algebra ℤ S] {h : MRing ι} {k₀ : K} {n : ℕ}
    (hh : IsMultiHomog h (blockDeg k₀ n)) {v w : (Σ k, ι k) → S} (hvw : ∀ i, v ⟨k₀, i⟩ = w ⟨k₀, i⟩) :
    aeval v h = aeval w h := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockPointNorm».«pn_aeval_congr_block» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_aeval_congr_block_44c7aa9c7c39
