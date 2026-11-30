-- Prove2me | Theorems.hex_9e.hex_85.Thm_CircuitLowerBound_stENP
-- name    : CircuitLowerBound.stENP
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:10:16.921366+00:00
-- url     : https://prove2.me/theorems/9e8522bf-d9a4-49d0-8195-7a53a940c3ed
-- title:
--   Circuit Lower Bound: st ENP
-- statement:
--   The language is in E^NP, first form.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Closed.lean#L43-L43
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Closed.lean#L43-L43

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_1f.hex_1b.Def_CircuitLowerBound_Main
import Definitions.hex_8e.hex_21.Def_CircuitLowerBound_Small
import Definitions.hex_da.hex_fd.Def_CircuitLowerBound_Tab_Complete
import Definitions.hex_92.hex_22.Def_CircuitLowerBound_Tab_Pack
import Definitions.hex_fd.hex_7a.Def_CircuitLowerBound_Tab_Table
import Definitions.hex_a7.hex_57.Def_CircuitLowerBound_Tab_Glue
import Definitions.hex_8f.hex_68.Def_CircuitLowerBound_Cert_TabF
import Definitions.hex_81.hex_5b.Def_CircuitLowerBound_Circ_Clause
import Definitions.hex_01.hex_10.Def_CircuitLowerBound_Circ_Norm
import Definitions.hex_82.hex_01.Def_CircuitLowerBound_Circ_Form
import Definitions.hex_73.hex_57.Def_CircuitLowerBound_Alg_Time
import Definitions.hex_8a.hex_aa.Def_CircuitLowerBound_ENP_Restart
import Definitions.hex_38.hex_76.Def_CircuitLowerBound_Oracle_Restart
import Definitions.hex_af.hex_5b.Def_CircuitLowerBound_Closed
set_option autoImplicit false
section
section
open CircuitLowerBound

theorem CircuitLowerBound.stENP : StENP := by sorry
