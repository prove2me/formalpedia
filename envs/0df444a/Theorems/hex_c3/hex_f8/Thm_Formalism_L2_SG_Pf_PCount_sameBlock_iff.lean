-- Prove2me | Theorems.hex_c3.hex_f8.Thm_Formalism_L2_SG_Pf_PCount_sameBlock_iff
-- name    : Formalism.L2.SG.Pf.PCount.sameBlock_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:10:49.356065+00:00
-- url     : https://prove2.me/theorems/c3f87a72-0411-5c1e-bb16-74008c4160e1
-- title:
--   PCount: same Block iff
-- statement:
--   The PCount construction uses the same Block iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCountOrb.lean#L65-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCountOrb.lean#L65-L94

import Definitions.hex_ec.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountLoc
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Definitions.hex_03.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOrb
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_f6.hex_ba.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_sameBlock_iff
import Theorems.hex_ca.hex_07.Thm_Formalism_MainNotions_LocalOrbitGerms_Germ_sameBlock_iff
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type*} [Zero K]

theorem Formalism.L2.SG.Pf.PCount.sameBlock_iff {E' : Type} [CommRing E'] (bs : List (E'ˣ × ℕ+)) (cs : List (K × ℕ))
    (hsz : bs.map (fun x => (x.2 : ℕ)) = cs.map Prod.snd) (a b : ℕ) (ha : a < (cs.map Prod.snd).sum)
    (hb : b < (cs.map Prod.snd).sum) : Loc.sameBlock bs a b = true ↔ pSt cs a = pSt cs b := by sorry
