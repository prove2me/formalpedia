-- Prove2me | Theorems.hex_ca.hex_c3.Thm_Formalism_L2_Col_recGLevP_fr
-- name    : Formalism.L2.Col.recGLevP_fr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T05:44:55.87876+00:00
-- url     : https://prove2.me/theorems/cac3db0d-6eb6-5d0a-b3c0-e0979c462436
-- title:
--   Col: rec GLev P fr
-- statement:
--   The Col construction uses the rec GLev P fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlRec.lean#L133-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlRec.lean#L133-L135

import Definitions.hex_c4.hex_c5.Def_Formalism_LocalToGlobal_Columns_TiedCls
import Definitions.hex_86.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedXp
import Definitions.hex_49.hex_67.Def_Formalism_LocalToGlobal_Columns_TiedGlev
import Definitions.hex_5a.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedGlChi
import Definitions.hex_0c.hex_3e.Def_Formalism_LocalToGlobal_Columns_TiedGlRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.UG Formalism.L2.DIV
open Formalism.L2.Forms (aOf skipOf fcOf InJ)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (S : GSplit (Pr := d.Pr) d.sp.cm) (hCh : d.Ch.Ok)
  (hl : d.lev = colLevS d.Ch) (hlP : d.levP = (rowTyG d.Ch (rPsharp d.Ch)).inv)

theorem Formalism.L2.Col.recGLevP_fr (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (u : d.what₂.Word) :
    (recGLevP a S hCh hlP hS hH hP u).fr = fun _ _ _ => 1 := by sorry
