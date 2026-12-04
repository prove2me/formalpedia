-- Prove2me | Theorems.hex_ae.hex_ce.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_LiftOrb_holds
-- name    : Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.LiftOrb_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:54:42.195279+00:00
-- url     : https://prove2.me/theorems/aece8d2e-e977-5ebf-adae-274a7e62ffb0
-- title:
--   Split Coefficient Components: Lift Orb holds
-- statement:
--   The Split Coefficient Components construction uses the Lift Orb holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/GaPlusThHolds.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/GaPlusThHolds.lean#L10-L10

import Mathlib
import Definitions.hex_0c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CrossOfComp
import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftFin
import Definitions.hex_0e.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefDensTh
import Definitions.hex_54.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GaPlusThHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
open Formalism.MainNotions.S.LocalSplitGroups

theorem Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.LiftOrb_holds : LiftOrb := by sorry
