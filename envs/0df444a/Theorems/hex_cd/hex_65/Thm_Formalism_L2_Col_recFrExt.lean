-- Prove2me | Theorems.hex_cd.hex_65.Thm_Formalism_L2_Col_recFrExt
-- name    : Formalism.L2.Col.recFrExt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:42:38.630017+00:00
-- url     : https://prove2.me/theorems/cd65820f-ea1b-5b37-b2ab-48613bc05984
-- title:
--   Col: rec Fr Ext
-- statement:
--   The Col construction uses the rec Fr Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlExt.lean#L19-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlExt.lean#L19-L72

import Definitions.hex_0c.hex_3e.Def_Formalism_LocalToGlobal_Columns_TiedGlRec
import Definitions.hex_51.hex_52.Def_Formalism_LocalToGlobal_Columns_TiedGlExt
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (S : GSplit (Pr := d.Pr) d.sp.cm) (hCh : d.Ch.Ok)
  (hl : d.lev = colLevS d.Ch) (hlP : d.levP = (rowTyG d.Ch (rPsharp d.Ch)).inv)
set_option maxHeartbeats 1000000

theorem Formalism.L2.Col.recFrExt (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (hP' : PtSurjP d) (u : d.what₂.Word)
    (hiX : ∀ (y : Fin (d.R.N d.R.m - 1) → d.host.E) (x : Fin (d.R.N d.R.m)),
      CF.iXc (d.colRec a) y x = if h : (x : ℕ) < d.R.N d.R.m - 1 then y ⟨x, h⟩ else 0) :
    CF.FrExt (D := d.colRec a) (u := u) (Pi.single (lastIdx (d.R.N d.R.m)) (d.piT u : d.host.E))
      (recGLev a S hCh hl hS hH hP u d.R.m le_rfl) (recGLevP a S hCh hlP hS hH hP' u) := by sorry
