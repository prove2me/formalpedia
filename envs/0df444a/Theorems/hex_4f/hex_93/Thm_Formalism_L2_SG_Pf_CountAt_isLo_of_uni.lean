-- Prove2me | Theorems.hex_4f.hex_93.Thm_Formalism_L2_SG_Pf_CountAt_isLo_of_uni
-- name    : Formalism.L2.SG.Pf.CountAt.isLo_of_uni
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:53:31.224617+00:00
-- url     : https://prove2.me/theorems/4f93cdba-7b12-52e9-8239-248aa108ec2a
-- title:
--   Count At: is Lo of uni
-- statement:
--   The Count At construction uses the is Lo of uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CountBaseT.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CountBaseT.lean#L21-L22

import Mathlib
import Definitions.hex_bc.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BaseAt
import Definitions.hex_01.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TargetFact
import Definitions.hex_25.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CountBase
import Definitions.hex_38.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumShift
import Definitions.hex_82.hex_42.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CountBaseT
import Theorems.hex_0e.hex_48.Thm_Formalism_L2_SG_Pf_PCount_isLo_of_uni

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.ProdE Formalism.L2.SG.Pf.ProdEP2Cut
  Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CountAt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Type*} [CommRing R] {n : ℕ}

theorem Formalism.L2.SG.Pf.CountAt.isLo_of_uni {L : Matrix (Fin n) (Fin n) R} (h : IsLoUni L) : IsLo L := by sorry
