-- Prove2me | Theorems.hex_d4.hex_4b.Thm_P2M_CoverDenseAlt_Rename__geoNum_map_6152d9f3aea9
-- name    : P2M_CoverDenseAlt_Rename__geoNum_map_6152d9f3aea9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:27:23.463126+00:00
-- url     : https://prove2.me/theorems/d44b2d3b-82a8-551e-bce7-4cf73a013989
-- title:
--   P2 M Cover Dense Alt Rename  geo Num map 6152d9f3aea9: P2 M Cover Dense Alt Rename  geo Num map 6152d9f3aea9
-- statement:
--   The P2 M Cover Dense Alt Rename  geo Num map 6152d9f3aea9 construction uses the P2 M Cover Dense Alt Rename  geo Num map 6152d9f3aea9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L105-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L105-L124

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)

theorem P2M_CoverDenseAlt_Rename__geoNum_map_6152d9f3aea9 (V : Ideal (MRing ι)) (hV : IsRelevant V) (a b : Fin 0 → K → ℤ)
    (hc : ∀ c c' : ∀ k, ι' k, (∀ k, (X ⟨k, c k⟩ : MRing ι') ∉ V.map (ren e)) →
      (∀ k, (X ⟨k, c' k⟩ : MRing ι') ∉ V.map (ren e)) →
      Nonempty ((MRing ι' ⧸ chartId (V.map (ren e)) c) ≃+* (MRing ι' ⧸ chartId (V.map (ren e)) c'))) :
    geoNum 0 (V.map (ren e)) a = geoNum 0 V b := by sorry

alias «CoverDenseAlt».«Rename₂».«geoNum_map» := P2M_CoverDenseAlt_Rename__geoNum_map_6152d9f3aea9
