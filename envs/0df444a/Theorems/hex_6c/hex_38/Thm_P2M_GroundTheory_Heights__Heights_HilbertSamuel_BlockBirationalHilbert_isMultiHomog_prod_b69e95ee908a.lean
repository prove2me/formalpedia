-- Prove2me | Theorems.hex_6c.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_isMultiHomog_prod_b69e95ee908a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_isMultiHomog_prod_b69e95ee908a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:17:34.423926+00:00
-- url     : https://prove2.me/theorems/6c38b0b4-79f3-5f79-a900-6f752f6a3359
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert is Multi Homog prod b69e95ee908a: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert is Multi Homog
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert is Multi Homog prod b69e95ee908a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert is Multi Homog prod b69e95ee908a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHeightsirationalHilb.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHeightsirationalHilb.lean#L34-L44

import Mathlib
import Definitions.hex_2e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHeightsirationalHilb
import Definitions.hex_90.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbFnValueSpan
import Definitions.hex_a9.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHeightsirationalHilb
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockBirationalHilbert
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_isMultiHomog_prod_b69e95ee908a {J : Type} (s : Finset J) (f : J → MRing ι) (d : J → K → ℕ)
    (h : ∀ j ∈ s, IsMultiHomog (f j) (d j)) : IsMultiHomog (∏ j ∈ s, f j) (∑ j ∈ s, d j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockBirationalHilbert».«isMultiHomog_prod» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_isMultiHomog_prod_b69e95ee908a
