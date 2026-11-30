-- Prove2me | Theorems.hex_b0.hex_50.Thm_IxMeans_MeansTie_primeSum_tied
-- name    : IxMeans.MeansTie.primeSum_tied
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:33:34.486672+00:00
-- url     : https://prove2.me/theorems/b0503c9b-faf5-5ea8-ae2b-6909289fdc27
-- title:
--   Means Tie: prime Sum tied
-- statement:
--   The Means Tie construction uses the prime Sum tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L205-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L205-L209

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

theorem IxMeans.MeansTie.primeSum_tied {P : MeansPack Tau ι} {Lv : Leaves Tau} (t : DefTie P Lv) :
    P.PrimeSum ↔ ∑ q ∈ Lv.SBDef P, (cppDef q + C7 * Lv.vddDef P q) * Real.log q ≤ 104 * P.L := by sorry
