-- Prove2me | Theorems.hex_ce.hex_c6.Thm_IxMeans_MeansPack_log_height_le_twice_log_scale
-- name    : IxMeans.MeansPack.log_height_le_twice_log_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:21:25.69319+00:00
-- url     : https://prove2.me/theorems/cec67d6b-89eb-5185-af4e-6885a02c9822
-- title:
--   Means Pack: log height le twice log scale
-- statement:
--   The Means Pack construction uses the log height le twice log scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/PackedMeans/IndexMeans/MeansPf.lean#L207-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/PackedMeans/IndexMeans/MeansPf.lean#L207-L221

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

theorem IxMeans.MeansPack.log_height_le_twice_log_scale (h : Rows P) (hd : P.HeightGapBound) : Real.log (P.B0 * P.rd) + |P.Lp| ≤ 2 * P.LL0 := by sorry
