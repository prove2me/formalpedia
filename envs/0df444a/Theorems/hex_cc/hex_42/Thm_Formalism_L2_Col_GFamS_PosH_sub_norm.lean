-- Prove2me | Theorems.hex_cc.hex_42.Thm_Formalism_L2_Col_GFamS_PosH_sub_norm
-- name    : Formalism.L2.Col.GFamS.PosH.sub_norm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:13.103286+00:00
-- url     : https://prove2.me/theorems/cc42601d-ac85-5338-ad75-1dfdf6f56498
-- title:
--   Pos H: sub norm
-- statement:
--   The Pos H construction uses the sub norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L146-L149

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_5d.hex_7c.Thm_Formalism_L2_Col_GFam_PosH_sub_norm
import Theorems.hex_12.hex_b3.Thm_Formalism_L2_Col_GSD_PosH_sub_norm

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
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFamS K)
variable {F}

theorem Formalism.L2.Col.GFamS.PosH.sub_norm {h : F.Ok} (hp : F.PosH h) (U : Submodule K F.Forms) (v : InfinitePlace K) (x : U) :
    normAt (F.subB h U) (restrFrame (F.subMat h U) (F.hGram h)) v x =
      normAt (F.hB h) (stdFrame (F.hGram h)) v (x : F.Forms) := by sorry
