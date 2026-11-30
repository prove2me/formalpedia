-- Prove2me | Theorems.hex_60.hex_fd.Thm_Formalism_L2_SG_Pf_LocVolPrim_latSpan_corr
-- name    : Formalism.L2.SG.Pf.LocVolPrim.latSpan_corr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:33:28.952897+00:00
-- url     : https://prove2.me/theorems/60fd3b01-d876-5222-8aaa-872c7e45da43
-- title:
--   Loc Vol Prim: lat Span corr
-- statement:
--   The Loc Vol Prim construction uses the lat Span corr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolPrim.lean#L357-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolPrim.lean#L357-L366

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

theorem Formalism.L2.SG.Pf.LocVolPrim.latSpan_corr {r : ℕ} (aa : Fin r → FractionalIdeal (𝓞 X.B.I.E)⁰ X.B.I.E)
    (aa2 : Fin r → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) (h : ∀ a, CorrFI X.ιE (aa a) (aa2 a))
    (w : Fin r → (VS D).V) (y : Fin X.B.I.n → X.B.I.E) :
    y ∈ PI.LocFramePrim.latSpan aa (fun a => crd X (w a)) ↔ cinv X y ∈ latSpanS aa2 w := by sorry
