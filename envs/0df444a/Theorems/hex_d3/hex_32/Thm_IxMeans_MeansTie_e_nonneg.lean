-- Prove2me | Theorems.hex_d3.hex_32.Thm_IxMeans_MeansTie_e_nonneg
-- name    : IxMeans.MeansTie.e_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:30.951127+00:00
-- url     : https://prove2.me/theorems/d3323ab0-866e-5391-be01-92d720496059
-- title:
--   Means Tie: e nonneg
-- statement:
--   The Means Tie construction uses the e nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L200-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L200-L203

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

theorem IxMeans.MeansTie.e_nonneg {P : MeansPack Tau ι} {Lv : Leaves Tau} (t : DefTie P Lv) (q : ℕ) : 0 ≤ P.e q := by sorry
