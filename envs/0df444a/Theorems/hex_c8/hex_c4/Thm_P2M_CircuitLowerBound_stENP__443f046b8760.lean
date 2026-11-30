-- Prove2me | Theorems.hex_c8.hex_c4.Thm_P2M_CircuitLowerBound_stENP__443f046b8760
-- name    : P2M_CircuitLowerBound_stENP__443f046b8760
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:39:28.77803+00:00
-- url     : https://prove2.me/theorems/c8c464c6-baa3-4bb5-8797-227e4846b733
-- title:
--   P2 M Circuit Lower Bound st ENP  443f046b8760: P2 M Circuit Lower Bound st ENP  443f046b8760
-- statement:
--   The language is in E^NP, second form.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Closed.lean#L40-L40
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Closed.lean#L40-L40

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

theorem P2M_CircuitLowerBound_stENP__443f046b8760 : StENP' := by sorry

alias «CircuitLowerBound».«stENP'» := P2M_CircuitLowerBound_stENP__443f046b8760
