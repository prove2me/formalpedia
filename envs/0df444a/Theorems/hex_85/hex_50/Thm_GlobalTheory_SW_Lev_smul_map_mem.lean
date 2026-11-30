-- Prove2me | Theorems.hex_85.hex_50.Thm_GlobalTheory_SW_Lev_smul_map_mem
-- name    : GlobalTheory.SW.Lev.smul_map_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:22:21.372686+00:00
-- url     : https://prove2.me/theorems/8550a17b-7132-4a25-83ab-7cf9e10ba881
-- title:
--   Lev: smul map mem
-- statement:
--   The Lev construction uses the smul map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelStructureProperties.lean#L129-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelStructureProperties.lean#L129-L133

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

theorem GlobalTheory.SW.Lev.smul_map_mem {L L' : Submodule O M} (f : M →ₗ[O] M) (h : ∀ v ∈ L, s • f v ∈ L') {v : M}
    (hv : v ∈ 𝔟 • L) : s • f v ∈ 𝔟 • L' := by sorry
