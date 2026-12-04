-- Prove2me | Theorems.hex_77.hex_1c.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_measurable__c_a96934bd61b5
-- name    : P2M_Formalism_L2_SG_Pf_NcReal_JX_measurable__c_a96934bd61b5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:39.343366+00:00
-- url     : https://prove2.me/theorems/771cca3c-875f-540d-b785-f02566479c82
-- title:
--   P2 M Formalism L2 SG Pf Nc Real JX measurable  c a96934bd61b5: P2 M Formalism L2 SG Pf Nc Real JX measurable  c a96934bd61b5
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Real JX measurable  c a96934bd61b5 construction uses the P2 M Formalism L2 SG Pf Nc Real JX measurable  c a96934bd61b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CMeasSbox.lean#L82-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CMeasSbox.lean#L82-L97

import Mathlib
import Definitions.hex_8e.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXCC
import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CMeasSbox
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

theorem P2M_Formalism_L2_SG_Pf_NcReal_JX_measurable__c_a96934bd61b5 : Measurable (Ψc (ι := ι) (r := r) (k := k)) := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcReal».«JX».«measurable_Ψc» := P2M_Formalism_L2_SG_Pf_NcReal_JX_measurable__c_a96934bd61b5
