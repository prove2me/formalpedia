-- Prove2me | Theorems.hex_c3.hex_17.Thm_IxMeans_MeansTie_sixth_bound_iff_defined
-- name    : IxMeans.MeansTie.sixth_bound_iff_defined
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:40:52.956389+00:00
-- url     : https://prove2.me/theorems/c3176d2c-947b-447c-a83f-ca7071d5ca31
-- title:
--   Means Tie: sixth bound iff defined
-- statement:
--   The Means Tie construction uses the sixth bound iff defined property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L211-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/MeansTie.lean#L211-L214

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

theorem IxMeans.MeansTie.sixth_bound_iff_defined {P : MeansPack Tau ι} {Lv : Leaves Tau} (t : DefTie P Lv) :
    P.I6 ↔ ∑ q ∈ P.e.support, Lv.eDef P q * Real.log q ≤ Ce * P.LL0 * P.U1 + Lv.PPeDef P + XWDef P := by sorry
