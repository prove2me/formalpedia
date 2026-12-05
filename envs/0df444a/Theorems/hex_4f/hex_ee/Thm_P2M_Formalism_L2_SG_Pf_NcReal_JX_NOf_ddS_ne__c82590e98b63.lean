-- Prove2me | Theorems.hex_4f.hex_ee.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_ddS_ne__c82590e98b63
-- name    : P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_ddS_ne__c82590e98b63
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:09:00.460563+00:00
-- url     : https://prove2.me/theorems/4fee3290-8aa6-5f31-a648-7a1772ea6fb1
-- title:
--   P2 M Formalism L2 SG Pf Nc Real JX NOf dd S ne  c82590e98b63: P2 M Formalism L2 SG Pf Nc Real JX NOf dd S ne  c82590e98b63
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Real JX NOf dd S ne  c82590e98b63 construction uses the P2 M Formalism L2 SG Pf Nc Real JX NOf dd S ne  c82590e98b63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/OneMemZpowZero.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/OneMemZpowZero.lean#L20-L20

import Mathlib
import Definitions.hex_48.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RowVGram
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_33.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
import Definitions.hex_ba.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_OneMemZpowZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FIE" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E

theorem P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_ddS_ne__c82590e98b63 : ddS D ≠ 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcReal».«JX».«NOf».«ddS_ne'» := P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_ddS_ne__c82590e98b63
