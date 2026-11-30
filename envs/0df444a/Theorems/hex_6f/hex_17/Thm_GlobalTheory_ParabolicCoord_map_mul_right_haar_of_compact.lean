-- Prove2me | Theorems.hex_6f.hex_17.Thm_GlobalTheory_ParabolicCoord_map_mul_right_haar_of_compact
-- name    : GlobalTheory.ParabolicCoord.map_mul_right_haar_of_compact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:46:39.506788+00:00
-- url     : https://prove2.me/theorems/6f17d697-a70b-5b5a-9e09-b81ee9616e98
-- title:
--   Parabolic Coord: map mul right haar of compact
-- statement:
--   The Parabolic Coord construction uses the map mul right haar of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientUnfolding.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientUnfolding.lean#L9-L21

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_be.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ParabolicCoord

theorem GlobalTheory.ParabolicCoord.map_mul_right_haar_of_compact {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (μK : Measure K) [μK.IsHaarMeasure] (k : K) :
    μK.map (fun x => x * k) = μK := by sorry
