-- Prove2me | Theorems.hex_4b.hex_0f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_patchC_of_full
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.patchC_of_full
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:57:40.289864+00:00
-- url     : https://prove2.me/theorems/4b0fd818-7fe0-5f51-bf6a-15d77ae3ae3e
-- title:
--   Frame Global Patching: patch C of full
-- statement:
--   The Frame Global Patching construction uses the patch C of full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FrGlobOfFull.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FrGlobOfFull.lean#L13-L14

import Mathlib
import Definitions.hex_72.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocEqOfLocFEq
import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrGlobOfFull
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
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V)}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.patchC_of_full (hL : LocFullC Zd u u' F0 what₂) : PatchC Zd u u' F0 what₂ := by sorry
