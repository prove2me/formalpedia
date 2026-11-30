-- Prove2me | Theorems.hex_4a.hex_4f.Thm_P2M_CoverDenseAlt_Rename__homogIdeal_map_d04c8dfcbde8
-- name    : P2M_CoverDenseAlt_Rename__homogIdeal_map_d04c8dfcbde8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:48:30.353104+00:00
-- url     : https://prove2.me/theorems/4a4fd755-4742-537e-b941-940ee69fdf3a
-- title:
--   P2 M Cover Dense Alt Rename  homog Ideal map d04c8dfcbde8: P2 M Cover Dense Alt Rename  homog Ideal map d04c8dfcbde8
-- statement:
--   The P2 M Cover Dense Alt Rename  homog Ideal map d04c8dfcbde8 construction uses the P2 M Cover Dense Alt Rename  homog Ideal map d04c8dfcbde8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L52-L57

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
omit [Fintype K]

theorem P2M_CoverDenseAlt_Rename__homogIdeal_map_d04c8dfcbde8 {V : Ideal (MRing ι)} (h : IsMultiHomogIdeal V) : IsMultiHomogIdeal (V.map (ren e)) := by sorry

alias «CoverDenseAlt».«Rename₂».«homogIdeal_map» := P2M_CoverDenseAlt_Rename__homogIdeal_map_d04c8dfcbde8
