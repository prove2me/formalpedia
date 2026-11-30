-- Prove2me | Theorems.hex_d6.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_blockWeight_apply_196903a3945e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_blockWeight_apply_196903a3945e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:16:28.835946+00:00
-- url     : https://prove2.me/theorems/d6926a01-7682-5e77-beec-c9010cc48d05
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded block Weight apply 196903a3945e: P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded block Weight apply 196903a3945e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded block Weight apply 196903a3945e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded block Weight apply 196903a3945e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PQuotPartGraded.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PQuotPartGraded.lean#L19-L24

import Mathlib
import Definitions.hex_67.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsQuotPartGraded
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.QuotPartGraded
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_blockWeight_apply_196903a3945e (d : (Σ k, ι k) →₀ ℕ) (k : K) :
    Finsupp.weight (blockWeight ι) d k = ∑ i, (d ⟨k, i⟩ : ℤ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«QuotPartGraded».«blockWeight_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_blockWeight_apply_196903a3945e
