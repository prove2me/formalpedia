-- Prove2me | Theorems.hex_d5.hex_d8.Thm_Formalism_L2_SG_Pf_LocVolPrim_span_corr
-- name    : Formalism.L2.SG.Pf.LocVolPrim.span_corr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:33:29.942789+00:00
-- url     : https://prove2.me/theorems/d5d87607-2ba6-5fc7-88a8-4bbfa159554a
-- title:
--   Loc Vol Prim: span corr
-- statement:
--   The Loc Vol Prim construction uses the span corr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolPrim.lean#L310-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolPrim.lean#L310-L344

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocVolPrim
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
  Formalism.L2.SG.HidaSetting
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.LocVolPrim.span_corr (S : Set (Fin X.B.I.n → X.B.I.E)) (S2 : Set (VS D).V) (h1 : ∀ y ∈ S, cinv X y ∈ S2)
    (h2 : ∀ x ∈ S2, crd X x ∈ S) (y : Fin X.B.I.n → X.B.I.E) :
    y ∈ Submodule.span (𝓞 X.B.I.E) S ↔ cinv X y ∈ Submodule.span (𝓞 D.host.E) S2 := by sorry
