-- Prove2me | Theorems.hex_60.hex_5f.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_map__c_f5734e0989db
-- name    : P2M_Formalism_L2_SG_Pf_NcReal_JX_map__c_f5734e0989db
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:16.044638+00:00
-- url     : https://prove2.me/theorems/605fb02b-28a7-5b82-acbc-27ac09b4cea0
-- title:
--   P2 M Formalism L2 SG Pf Nc Real JX map  c f5734e0989db: P2 M Formalism L2 SG Pf Nc Real JX map  c f5734e0989db
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Real JX map  c f5734e0989db construction uses the P2 M Formalism L2 SG Pf Nc Real JX map  c f5734e0989db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CMeasSbox.lean#L185-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CMeasSbox.lean#L185-L201

import Mathlib
import Definitions.hex_8e.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXCC
import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CMeasSbox
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ι : Type} [Fintype ι] {r k : ℕ}

theorem P2M_Formalism_L2_SG_Pf_NcReal_JX_map__c_f5734e0989db : (Measure.pi (cMeas ι k (r := r))).map Φc = volume := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcReal».«JX».«map_Φc» := P2M_Formalism_L2_SG_Pf_NcReal_JX_map__c_f5734e0989db
