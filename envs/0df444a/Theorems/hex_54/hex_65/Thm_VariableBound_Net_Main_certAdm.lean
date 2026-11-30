-- Prove2me | Theorems.hex_54.hex_65.Thm_VariableBound_Net_Main_certAdm
-- name    : VariableBound.Net.Main.certAdm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:13:08.845211+00:00
-- url     : https://prove2.me/theorems/5465c997-aa4e-4a5a-8e42-d9550cef89cf
-- title:
--   Main: cert Adm
-- statement:
--   The test «admissible» is polynomial-time, for g given in unary and the other arguments
--   polynomial-time (`StCertAdm`).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Main.lean#L125-L125
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Main.lean#L125-L125

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_84.hex_64.Def_VariableBound_Net_Defs
import Definitions.hex_7c.hex_a4.Def_VariableBound_Net_Rank
import Definitions.hex_ce.hex_a3.Def_VariableBound_Net_CertRank
import Definitions.hex_61.hex_b2.Def_VariableBound_Net_Val
import Definitions.hex_3c.hex_f9.Def_VariableBound_Net_Prof
import Definitions.hex_08.hex_32.Def_VariableBound_Net_Tuples
import Definitions.hex_22.hex_1e.Def_VariableBound_Net_Total
import Definitions.hex_0c.hex_5c.Def_VariableBound_Net_SizeU
import Definitions.hex_1f.hex_2d.Def_VariableBound_Net_SizeB
import Definitions.hex_89.hex_72.Def_VariableBound_Net_SizeP
import Definitions.hex_a0.hex_80.Def_VariableBound_Net_SizeSmall
import Definitions.hex_16.hex_44.Def_VariableBound_Net_Fit
import Definitions.hex_c5.hex_8a.Def_VariableBound_Net_Ev
import Definitions.hex_3e.hex_f5.Def_VariableBound_Net_CertNet
import Definitions.hex_fa.hex_0f.Def_VariableBound_Net_CertEv
import Definitions.hex_dd.hex_d7.Def_VariableBound_StepParity
import Definitions.hex_30.hex_2f.Def_VariableBound_Params_Ineq
import Definitions.hex_87.hex_96.Def_ClauseBound_Alg_TopNet
import Definitions.hex_25.hex_0a.Def_ClauseBound_Alg_CertTopNet
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Definitions.hex_d8.hex_ad.Def_VariableBound_Net_Main
import Theorems.hex_fa.hex_85.Thm_PaddedDescent_F_certAdm

set_option autoImplicit false
section
section
open VariableBound VariableBound.Net VariableBound.Net.Main

theorem VariableBound.Net.Main.certAdm : StCertAdm := by sorry
