-- Prove2me | Theorems.hex_7e.hex_ca.Thm_Formalism_L2_SG_Pf_PCount_leadM_add_corner
-- name    : Formalism.L2.SG.Pf.PCount.leadM_add_corner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:23:09.186+00:00
-- url     : https://prove2.me/theorems/7eca23f3-931a-5eeb-9f0e-259150e73d24
-- title:
--   PCount: lead M add corner
-- statement:
--   The PCount construction uses the lead M add corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeadMAddCorner.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeadMAddCorner.lean#L47-L53

import Definitions.hex_e2.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfSteps
import Definitions.hex_ae.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadMAddCorner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open Formalism.MainNotions.S Formalism.L2.SG.Pf.AtPt
variable {K K' : Type*} [CommRing K] [CommRing K']

theorem Formalism.L2.SG.Pf.PCount.leadM_add_corner {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (c : K) :
    leadM (A + c • Ecorner r) r = leadM A r := by sorry
