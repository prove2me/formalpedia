-- Prove2me | Theorems.hex_c1.hex_51.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_srLift_of_finMax
-- name    : Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.srLift_of_finMax
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:37:53.389664+00:00
-- url     : https://prove2.me/theorems/c1510893-d978-5750-b24a-8f30a7e38135
-- title:
--   Split Coefficient Components: sr Lift of fin Max
-- statement:
--   The Split Coefficient Components construction uses the sr Lift of fin Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SRLiftM.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SRLiftM.lean#L12-L14

import Mathlib
import Definitions.hex_f2.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftGen
import Definitions.hex_08.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLift
import Definitions.hex_96.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents

theorem Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.srLift_of_finMax (h : RFinMax) : SRLift := by sorry
