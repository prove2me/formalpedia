-- Prove2me | Theorems.hex_4f.hex_dd.Thm_Formalism_L2_SG_Pf_PCount_leadM_map
-- name    : Formalism.L2.SG.Pf.PCount.leadM_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:13:15.081211+00:00
-- url     : https://prove2.me/theorems/4fdd0812-f895-59cd-93c6-e36a837a77c5
-- title:
--   PCount: lead M map
-- statement:
--   The PCount construction uses the lead M map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeadMAddCorner.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeadMAddCorner.lean#L19-L24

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

theorem Formalism.L2.SG.Pf.PCount.leadM_map {m : ℕ} (f : K →+* K') (A : Matrix (Fin m) (Fin m) K) (l : ℕ) :
    leadM (A.map f) l = f (leadM A l) := by sorry
