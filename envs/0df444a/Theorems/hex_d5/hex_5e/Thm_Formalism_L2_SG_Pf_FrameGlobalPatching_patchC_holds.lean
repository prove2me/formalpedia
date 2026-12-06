-- Prove2me | Theorems.hex_d5.hex_5e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_patchC_holds
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.patchC_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:14.51802+00:00
-- url     : https://prove2.me/theorems/d55e6c86-22c1-5b28-85a7-0377bb30d8f4
-- title:
--   Frame Global Patching: patch C holds
-- statement:
--   The Frame Global Patching construction uses the patch C holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FrGlobOfFstar.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FrGlobOfFstar.lean#L17-L17

import Mathlib
import Definitions.hex_a7.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BcPFrame
import Definitions.hex_86.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrGlobOfFstar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
  (what₂ : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V))

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.patchC_holds : PatchC Zd u u' F0 what₂ := by sorry
