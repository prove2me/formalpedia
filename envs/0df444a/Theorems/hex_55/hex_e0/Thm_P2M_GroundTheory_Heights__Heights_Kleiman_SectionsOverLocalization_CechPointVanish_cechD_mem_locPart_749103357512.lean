-- Prove2me | Theorems.hex_55.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_cechD_mem_locPart_749103357512
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_cechD_mem_locPart_749103357512
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:32:16.015157+00:00
-- url     : https://prove2.me/theorems/55e052ec-0c20-5526-abc1-5fb3249515d3
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Vanish cech D mem loc Part 749103357512: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech P
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Vanish cech D mem loc Part 749103357512 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Vanish cech D mem loc Part 749103357512 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellResMemLocPart.lean#L122-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellResMemLocPart.lean#L122-L134

import Mathlib
import Definitions.hex_09.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldChartRingOverPnPtZero
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_dd.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisMore
import Definitions.hex_a2.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellResMemLocPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon CechC cellRes faceSign cechD locPart cechCc cechZc cechBc cechHc
  mIdealOver mConeMapOver chartRingOver quotPart)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechPointVanish
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)] {Ω : Type} [Field Ω] [Algebra F Ω] {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_cechD_mem_locPart_749103357512 (β : K → ℤ) (n : ℕ) {f : CechC F ι (MRingOver F ι ⧸ mIdealOver F y) n}
    (hf : f ∈ cechCc ι (quotPart F (mIdealOver F y)) β n) (I : Cell K ι (n + 1)) :
    cechD F ι _ n f I ∈ locPart ι (quotPart F (mIdealOver F y)) (cellMon F I.1) β := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechPointVanish».«cechD_mem_locPart» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_cechD_mem_locPart_749103357512
