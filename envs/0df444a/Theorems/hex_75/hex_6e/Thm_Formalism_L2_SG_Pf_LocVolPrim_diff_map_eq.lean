-- Prove2me | Theorems.hex_75.hex_6e.Thm_Formalism_L2_SG_Pf_LocVolPrim_diff_map_eq
-- name    : Formalism.L2.SG.Pf.LocVolPrim.diff_map_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:34:35.809205+00:00
-- url     : https://prove2.me/theorems/756e2d55-9446-5f58-8ff9-bbb58c5990c9
-- title:
--   Loc Vol Prim: diff map eq
-- statement:
--   The Loc Vol Prim construction uses the diff map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolPrim.lean#L154-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolPrim.lean#L154-L164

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
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable (ι : K ≃+* L)

theorem Formalism.L2.SG.Pf.LocVolPrim.diff_map_eq :
    Ideal.map (intEquiv ι : 𝓞 K →+* 𝓞 L) (differentIdeal ℤ (𝓞 K)) = differentIdeal ℤ (𝓞 L) := by sorry
