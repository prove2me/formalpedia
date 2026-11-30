-- Prove2me | Theorems.hex_91.hex_2f.Thm_IxMeans_MeansTie_kap_anchor
-- name    : IxMeans.MeansTie.kap_anchor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:40.249604+00:00
-- url     : https://prove2.me/theorems/912f20a9-6c42-599c-aabe-2b2d5516e3d9
-- title:
--   Means Tie: kap anchor
-- statement:
--   The Means Tie construction uses the kap anchor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L304-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L304-L311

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

theorem IxMeans.MeansTie.kap_anchor (N p A j : ℕ) (hA : A < N) (hp : p = A + 1 + j) :
    kap N p ⟨A, hA⟩ = (N : ℝ) - 1 - 2 * j := by sorry
