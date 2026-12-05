-- Prove2me | Theorems.hex_d9.hex_db.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_gram_flag
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP.gram_flag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:14.204578+00:00
-- url     : https://prove2.me/theorems/d9db2730-858e-5d93-8e89-b6ca61df2916
-- title:
--   NMove P: gram flag
-- statement:
--   The NMove P construction uses the gram flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarNMove.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarNMove.lean#L61-L69

import Mathlib
import Definitions.hex_0a.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFwd
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
variable {S} {r : ℕ}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP.gram_flag {T : E} (P Q : FlagG S r T) (a c : Fin (r + 1)) :
    S.hT (Q.fvec a) (Q.fvec c) = S.hT (P.fvec a) (P.fvec c) := by sorry
