-- Prove2me | Theorems.hex_91.hex_16.Thm_GlobalTheory_SW_Lev_cong_of_red
-- name    : GlobalTheory.SW.Lev.cong_of_red
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:21:08.489231+00:00
-- url     : https://prove2.me/theorems/9116fedc-5369-57c7-ad88-fba43a2233dc
-- title:
--   Lev: cong of red
-- statement:
--   The Lev construction uses the cong of red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelStructureProperties.lean#L459-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelStructureProperties.lean#L459-L464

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (D : Level X)
variable {D}

theorem GlobalTheory.SW.Lev.cong_of_red {u u' : Fin r → Fin r → E} {k : GL (Fin r) (𝓞 E ⧸ D.𝔪)}
    (h : D.Red u k) (h' : D.Red u' k) (i) : Cong X D.𝔪 (u i) (u' i) := by sorry
