-- Prove2me | Theorems.hex_c4.hex_d3.Thm_IxMeans_MeansTie_first_gap_vector_anchored
-- name    : IxMeans.MeansTie.first_gap_vector_anchored
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:29.967234+00:00
-- url     : https://prove2.me/theorems/c4d3c6bd-c3ef-58f6-9090-c24e003e0b42
-- title:
--   Means Tie: first gap vector anchored
-- statement:
--   The Means Tie construction uses the first gap vector anchored property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L61-L62

import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Definitions.hex_1e.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_MeansTie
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
open IxMeans IxMeans.MeansTie

theorem IxMeans.MeansTie.first_gap_vector_anchored (N p A T D : ℕ) (c0 : ℝ) (u : Fin N → ℝ) (h : A < N) :
    firstGapVector N p A T D c0 u ⟨A, h⟩ = 0 := by sorry
