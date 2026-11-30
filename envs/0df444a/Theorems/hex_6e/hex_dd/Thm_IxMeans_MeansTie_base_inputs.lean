-- Prove2me | Theorems.hex_6e.hex_dd.Thm_IxMeans_MeansTie_base_inputs
-- name    : IxMeans.MeansTie.base_inputs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:30.971315+00:00
-- url     : https://prove2.me/theorems/6edd29d6-c963-52c5-88cc-9142c8b9bbe8
-- title:
--   Means Tie: base inputs
-- statement:
--   The Means Tie construction uses the base inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L328-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L328-L353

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
variable {Tau ι : Type} [Fintype Tau] [Fintype ι]

theorem IxMeans.MeansTie.base_inputs :
    DefTie (packOf basePack baseLeaves 0) baseLeaves ∧ Rows (packOf basePack baseLeaves 0) ∧
      (packOf basePack baseLeaves 0).PrimeSum ∧ (packOf basePack baseLeaves 0).I6 := by sorry
