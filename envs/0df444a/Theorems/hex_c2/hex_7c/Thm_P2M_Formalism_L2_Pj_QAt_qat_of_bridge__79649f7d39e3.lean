-- Prove2me | Theorems.hex_c2.hex_7c.Thm_P2M_Formalism_L2_Pj_QAt_qat_of_bridge__79649f7d39e3
-- name    : P2M_Formalism_L2_Pj_QAt_qat_of_bridge__79649f7d39e3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:56:58.460125+00:00
-- url     : https://prove2.me/theorems/c27c1193-bb12-5ef0-8c30-c05b79131cdd
-- title:
--   P2 M Formalism L2 Pj QAt qat of bridge  79649f7d39e3: P2 M Formalism L2 Pj QAt qat of bridge  79649f7d39e3
-- statement:
--   The P2 M Formalism L2 Pj QAt qat of bridge  79649f7d39e3 construction uses the P2 M Formalism L2 Pj QAt qat of bridge  79649f7d39e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/QatOfBridgeAlt.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/QatOfBridgeAlt.lean#L11-L15

import Definitions.hex_2e.hex_40.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridge
import Definitions.hex_af.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QuotLocalOfQuotientLength
import Definitions.hex_f3.hex_cd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_LenDescentOfLengthBaseChangeLocal
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions
variable {D : D7}

theorem P2M_Formalism_L2_Pj_QAt_qat_of_bridge__79649f7d39e3 (large₂ : SizeData₂ D) (B : WeightFamilies.Prov D) (j : ℕ) (ka : WeightFamilies.Wt D j)
    (CR Ck Ch Ah Cc Ac T c : ℝ) (hlat : Submodule.IsLattice B.KO (B.Mlat j ka))
    (hbr : QBridgeAt large₂ B j ka CR Ch Ah Cc Ac T c) :
    Formalism.MainNotions.Gaps.EtaleWeightGaps.QAt large₂ B j ka CR Ck Ch Ah Cc Ac T c := by sorry

alias «Formalism».«L2».«Pj».«QAt».«qat_of_bridge'» := P2M_Formalism_L2_Pj_QAt_qat_of_bridge__79649f7d39e3
