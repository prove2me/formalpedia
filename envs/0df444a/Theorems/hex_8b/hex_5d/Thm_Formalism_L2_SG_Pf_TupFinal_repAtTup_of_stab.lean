-- Prove2me | Theorems.hex_8b.hex_5d.Thm_Formalism_L2_SG_Pf_TupFinal_repAtTup_of_stab
-- name    : Formalism.L2.SG.Pf.TupFinal.repAtTup_of_stab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:32:54.708562+00:00
-- url     : https://prove2.me/theorems/8b5de5d6-47d4-5112-b7d9-09c2aeaf61c5
-- title:
--   Tup Final: rep At Tup of stab
-- statement:
--   The Tup Final construction uses the rep At Tup of stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupFinal.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupFinal.lean#L12-L15

import Mathlib
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto
import Definitions.hex_bc.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GlobMoveOf
import Definitions.hex_d6.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemDdSPow
import Definitions.hex_8f.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupFinal
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG

theorem Formalism.L2.SG.Pf.TupFinal.repAtTup_of_stab {D : D7} (Zd : TermLoc.LocDat D) (u u' : D.what₂.Word)
    (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)) (what₂ : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V))
    (hS : Pf.TupGlob.StabApprox Zd u u') : Pf.FibPart.RepAtTup Zd.M Zd.δ u u' F0 what₂ := by sorry
