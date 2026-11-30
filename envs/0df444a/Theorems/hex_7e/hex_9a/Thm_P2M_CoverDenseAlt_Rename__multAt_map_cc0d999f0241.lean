-- Prove2me | Theorems.hex_7e.hex_9a.Thm_P2M_CoverDenseAlt_Rename__multAt_map_cc0d999f0241
-- name    : P2M_CoverDenseAlt_Rename__multAt_map_cc0d999f0241
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:54:44.176432+00:00
-- url     : https://prove2.me/theorems/7e9a3927-39d6-41b9-9513-7343f9acd4fb
-- title:
--   P2 M Cover Dense Alt Rename  mult At map cc0d999f0241: P2 M Cover Dense Alt Rename  mult At map cc0d999f0241
-- statement:
--   The P2 M Cover Dense Alt Rename  mult At map cc0d999f0241 construction uses the P2 M Cover Dense Alt Rename  mult At map cc0d999f0241 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L84-L91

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
omit [Fintype K] [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]

theorem P2M_CoverDenseAlt_Rename__multAt_map_cc0d999f0241 (J V : Ideal (MRing ι)) : multAt (J.map (ren e)) (V.map (ren e)) = multAt J V := by sorry

alias «CoverDenseAlt».«Rename₂».«multAt_map» := P2M_CoverDenseAlt_Rename__multAt_map_cc0d999f0241
