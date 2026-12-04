-- Prove2me | Theorems.hex_a9.hex_b3.Thm_Formalism_L2_Col_GFam_PosH_sub_maj
-- name    : Formalism.L2.Col.GFam.PosH.sub_maj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:45:15.70273+00:00
-- url     : https://prove2.me/theorems/a9b30d8b-d7a3-5bf2-bc5c-8596687c01b5
-- title:
--   Pos H: sub maj
-- statement:
--   The Pos H construction uses the sub maj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FiniteDimensionalForms.lean#L144-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FiniteDimensionalForms.lean#L144-L149

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Theorems.hex_64.hex_97.Thm_Formalism_L2_Col_GSD_PosH_sub_maj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFam K)
variable {F}

theorem Formalism.L2.Col.GFam.PosH.sub_maj {h : F.Ok} (hp : F.PosH h) (U : Submodule K F.Forms) (v : InfinitePlace K) (x y : U) :
    majAt (F.subB h U) (restrFrame (F.subMat h U) (F.hGram h)) v x y =
      majAt (F.hB h) (stdFrame (F.hGram h)) v (x : F.Forms) (y : F.Forms) := by sorry
