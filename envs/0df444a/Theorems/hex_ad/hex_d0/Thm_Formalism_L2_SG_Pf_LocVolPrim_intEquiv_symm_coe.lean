-- Prove2me | Theorems.hex_ad.hex_d0.Thm_Formalism_L2_SG_Pf_LocVolPrim_intEquiv_symm_coe
-- name    : Formalism.L2.SG.Pf.LocVolPrim.intEquiv_symm_coe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:54:44.994338+00:00
-- url     : https://prove2.me/theorems/add046cf-6d30-5017-891c-84763fa26528
-- title:
--   Loc Vol Prim: int Equiv symm coe
-- statement:
--   The Loc Vol Prim construction uses the int Equiv symm coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolPrim.lean#L253-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolPrim.lean#L253-L257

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

theorem Formalism.L2.SG.Pf.LocVolPrim.intEquiv_symm_coe {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (ι : K ≃+* L)
    (t : 𝓞 L) : (((intEquiv ι).symm t : 𝓞 K) : K) = ι.symm (t : L) := by sorry
