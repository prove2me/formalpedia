-- Prove2me | Theorems.hex_a7.hex_02.Thm_Formalism_L2_SG_Pf_Coef_sUp_sgT
-- name    : Formalism.L2.SG.Pf.Coef.sUp_sgT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:16:42.756918+00:00
-- url     : https://prove2.me/theorems/a7026b7f-87b1-5029-a9fb-793a8c165fa2
-- title:
--   Coef: s Up sg T
-- statement:
--   The Coef construction uses the s Up sg T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefPhaseG.lean#L146-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefPhaseG.lean#L146-L158

import Definitions.hex_cc.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseL
import Definitions.hex_ec.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountLoc
import Definitions.hex_f6.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseG
import Theorems.hex_a5.hex_82.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
open Classical ValuativeRel
variable {R : Type} [CommRing R] {r : ℕ}

theorem Formalism.L2.SG.Pf.Coef.sUp_sgT (A : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : Formalism.DoubleCosetMeasures.sUp (Sg R r * A.transpose * Sg R r) = -Formalism.DoubleCosetMeasures.sLow A := by sorry
