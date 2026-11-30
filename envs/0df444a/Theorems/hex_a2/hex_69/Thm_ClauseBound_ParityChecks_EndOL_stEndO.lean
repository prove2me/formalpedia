-- Prove2me | Theorems.hex_a2.hex_69.Thm_ClauseBound_ParityChecks_EndOL_stEndO
-- name    : ClauseBound.ParityChecks.EndOL.stEndO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:36:08.410604+00:00
-- url     : https://prove2.me/theorems/a26918de-5832-4c47-a42e-d6ca1cc1c99c
-- title:
--   End OL: st End O
-- statement:
--   The padding machine, run on the function and the exponent function of a solver with a sequence
--   of levels, counts within C·2^(C·n·r(n)) steps.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/ParityChecks/EndOL.lean#L48-L155
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/ParityChecks/EndOL.lean#L48-L155

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9b.hex_0a.Def_ClauseBound_ParityChecks_TopDefs
import Definitions.hex_bf.hex_7c.Def_ClauseBound_TopN_End
import Definitions.hex_4c.hex_23.Def_ClauseBound_Alg_End
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_b8.hex_02.Def_ClauseBound_ParityChecks_EndOL
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.EndOL
open Groundwork Turing PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.Alg.End ClauseBound.TopN ClauseBound.TopN.End ClauseBound.ParityChecks

theorem ClauseBound.ParityChecks.EndOL.stEndO (hP : StPaddedW) (hC : StCorrectO) (hK : StCertO) (hA : StArithO) : StEndO := by sorry
