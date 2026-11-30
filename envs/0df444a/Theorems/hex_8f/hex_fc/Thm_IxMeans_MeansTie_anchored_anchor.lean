-- Prove2me | Theorems.hex_8f.hex_fc.Thm_IxMeans_MeansTie_anchored_anchor
-- name    : IxMeans.MeansTie.anchored_anchor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:43:36.65531+00:00
-- url     : https://prove2.me/theorems/8ffc4a27-b487-4d68-bb37-6e844021cffa
-- title:
--   Means Tie: anchored anchor
-- statement:
--   The Means Tie construction uses the anchored anchor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L47-L50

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

theorem IxMeans.MeansTie.anchored_anchor {N : ℕ} (G : ℕ → ℝ) (A : ℕ) (h : A < N) : anchored (N := N) G A ⟨A, h⟩ = 0 := by sorry
