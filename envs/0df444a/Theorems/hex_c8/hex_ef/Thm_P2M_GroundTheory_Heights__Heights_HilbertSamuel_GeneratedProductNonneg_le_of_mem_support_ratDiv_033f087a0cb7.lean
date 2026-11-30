-- Prove2me | Theorems.hex_c8.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedProductNonneg_le_of_mem_support_ratDiv_033f087a0cb7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedProductNonneg_le_of_mem_support_ratDiv_033f087a0cb7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:51.987945+00:00
-- url     : https://prove2.me/theorems/c8efc498-fcef-51c5-bbd6-31345b171798
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Product Nonneg le of mem support rat Div 033f087a0cb7: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Product Nonneg le of me
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Product Nonneg le of mem support rat Div 033f087a0cb7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Product Nonneg le of mem support rat Div 033f087a0cb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedProductNonneg.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedProductNonneg.lean#L18-L33

import Mathlib
import Definitions.hex_20.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedProductNonneg
import Definitions.hex_f6.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedRestrict
import Definitions.hex_71.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedEffectiveSection
import Definitions.hex_3e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKleimanNefF
import Definitions.hex_0b.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedProductNonneg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedProductNonneg
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedProductNonneg_le_of_mem_support_ratDiv_033f087a0cb7 {V : Ideal (MRingOver F ι)} {f g : MRingOver F ι} {W : Ideal (MRingOver F ι)}
    (hW : W ∈ (ratDiv V f g).support) : V ≤ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedProductNonneg».«le_of_mem_support_ratDiv» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedProductNonneg_le_of_mem_support_ratDiv_033f087a0cb7
