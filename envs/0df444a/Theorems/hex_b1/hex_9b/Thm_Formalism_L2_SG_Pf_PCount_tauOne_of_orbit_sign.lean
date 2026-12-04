-- Prove2me | Theorems.hex_b1.hex_9b.Thm_Formalism_L2_SG_Pf_PCount_tauOne_of_orbit_sign
-- name    : Formalism.L2.SG.Pf.PCount.tauOne_of_orbit_sign
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:35:10.958291+00:00
-- url     : https://prove2.me/theorems/b19b7039-ce19-5a23-b2a7-b8a0f7c38c2c
-- title:
--   PCount: tau One of orbit sign
-- statement:
--   The PCount construction uses the tau One of orbit sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZzPlusSecondProjection.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZzPlusSecondProjection.lean#L58-L59

import Definitions.hex_38.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountP
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_79.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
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
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
variable {Zd u u' F0 what₂}

theorem Formalism.L2.SG.Pf.PCount.tauOne_of_orbit_sign (hZ : CtxP u u' F0 what₂ → ZZOrbT Zd u u' F0 what₂) (hS : ClsSgn Zd) : TauOneReduction Zd u u' F0 what₂ := by sorry
