-- Prove2me | Theorems.hex_6e.hex_2e.Thm_Formalism_L2_SG_Pf_LocVolPrim_isIntegral_iff_of_ringEquiv
-- name    : Formalism.L2.SG.Pf.LocVolPrim.isIntegral_iff_of_ringEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:33:27.476719+00:00
-- url     : https://prove2.me/theorems/6e2e3ee0-5c0c-56f1-88c5-c0b5092628bb
-- title:
--   Loc Vol Prim: is Integral iff of ring Equiv
-- statement:
--   The Loc Vol Prim construction uses the is Integral iff of ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolPrim.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolPrim.lean#L17-L22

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

theorem Formalism.L2.SG.Pf.LocVolPrim.isIntegral_iff_of_ringEquiv (ι : K ≃+* L) (x : K) : IsIntegral ℤ (ι x) ↔ IsIntegral ℤ x := by sorry
