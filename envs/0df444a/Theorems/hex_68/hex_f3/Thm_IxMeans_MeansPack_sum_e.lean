-- Prove2me | Theorems.hex_68.hex_f3.Thm_IxMeans_MeansPack_sum_e
-- name    : IxMeans.MeansPack.sum_e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:23:49.298434+00:00
-- url     : https://prove2.me/theorems/68f3b233-3d43-5bc6-b843-86864fdf0b0b
-- title:
--   Means Pack: sum e
-- statement:
--   The Means Pack construction uses the sum e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/PackedMeans/IndexMeans/MeansPf.lean#L242-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/PackedMeans/IndexMeans/MeansPf.lean#L242-L249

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

theorem IxMeans.MeansPack.sum_e : ∑ p ∈ P.Sp, P.e p * Real.log p = ∑ p ∈ P.e.support, P.e p * Real.log p := by sorry
