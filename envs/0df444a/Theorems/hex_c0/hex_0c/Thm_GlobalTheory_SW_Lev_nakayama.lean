-- Prove2me | Theorems.hex_c0.hex_0c.Thm_GlobalTheory_SW_Lev_nakayama
-- name    : GlobalTheory.SW.Lev.nakayama
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:20:28.185576+00:00
-- url     : https://prove2.me/theorems/c00cea17-9ade-5c1d-8d31-f8d0b9f071e7
-- title:
--   Lev: nakayama
-- statement:
--   The Lev construction uses the nakayama property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelStructureProperties.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelStructureProperties.lean#L123-L127

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {O : Type} [CommRing O] {𝔞 𝔟 : Ideal O} {s t : O}
variable {M : Type} [AddCommGroup M] [Module O M]

theorem GlobalTheory.SW.Lev.nakayama {L N : Submodule O M} (hL : L.FG) (h : L ≤ N ⊔ 𝔞 • L) :
    ∃ s, IsCoprime (Ideal.span {s}) 𝔞 ∧ ∀ v ∈ L, s • v ∈ N := by sorry
