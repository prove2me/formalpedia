-- Prove2me | Theorems.hex_8d.hex_8a.Thm_Formalism_L2_SG_Pf_LocVolPrim_sup_corr
-- name    : Formalism.L2.SG.Pf.LocVolPrim.sup_corr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:33:30.466252+00:00
-- url     : https://prove2.me/theorems/8d8af777-7579-55c6-996b-767afaad6631
-- title:
--   Loc Vol Prim: sup corr
-- statement:
--   The Loc Vol Prim construction uses the sup corr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolPrim.lean#L346-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolPrim.lean#L346-L355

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

theorem Formalism.L2.SG.Pf.LocVolPrim.sup_corr {A B : Submodule (𝓞 X.B.I.E) (Fin X.B.I.n → X.B.I.E)} {A2 B2 : Submodule (𝓞 D.host.E) (VS D).V}
    (hA : ∀ y, y ∈ A ↔ cinv X y ∈ A2) (hB : ∀ y, y ∈ B ↔ cinv X y ∈ B2) (y : Fin X.B.I.n → X.B.I.E) :
    y ∈ A ⊔ B ↔ cinv X y ∈ A2 ⊔ B2 := by sorry
