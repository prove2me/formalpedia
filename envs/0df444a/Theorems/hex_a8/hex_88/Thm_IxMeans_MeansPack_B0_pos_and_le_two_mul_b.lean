-- Prove2me | Theorems.hex_a8.hex_88.Thm_IxMeans_MeansPack_B0_pos_and_le_two_mul_b
-- name    : IxMeans.MeansPack.B0_pos_and_le_two_mul_b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:21:26.102133+00:00
-- url     : https://prove2.me/theorems/a8882758-bdf8-5286-b5d4-fceb7b02b92b
-- title:
--   Means Pack: B0 pos and le two mul b
-- statement:
--   The Means Pack construction uses the B0 pos and le two mul b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/PackedMeans/IndexMeans/MeansPf.lean#L155-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/PackedMeans/IndexMeans/MeansPf.lean#L155-L174

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open IxMeans
open IxMeans.MeansPack
variable {Tau ι : Type} [Fintype Tau] [Fintype ι] (P : MeansPack Tau ι)

theorem IxMeans.MeansPack.B0_pos_and_le_two_mul_b (h : Rows P) (hd : P.HeightGapBound) : 0 < P.B0 ∧ P.B0 ≤ 2 * P.b := by sorry
