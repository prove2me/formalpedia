-- Prove2me | Theorems.hex_6e.hex_c4.Thm_Eight_SecCrossing_Cert_rAt_polyT
-- name    : Eight.SecCrossing_Cert.rAt_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:54:49.885073+00:00
-- url     : https://prove2.me/theorems/6ec4a9fe-f173-439a-afa7-21bf3ac6d6b3
-- title:
--   Sec Crossing Cert: r At poly T
-- statement:
--   R at the block number s.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Cert.lean#L83-L86
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Cert.lean#L83-L86

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e1.hex_af.Def_Eight_SecCrossing_PolyDefs
import Definitions.hex_07.hex_d6.Def_Eight_SecCrossing_MulOut
import Definitions.hex_44.hex_1f.Def_SingleBitPieces_SecCrossing_PolyA
import Definitions.hex_c1.hex_1c.Def_ToTuring_Lib_Table
import Definitions.hex_77.hex_ba.Def_Eight_SecCrossing_Cert
set_option autoImplicit false
section
section
open Eight
open Groundwork PaddedDescent.F ClauseBound.Alg SingleBitPieces.SecCrossing_PolyA
open Eight.SecCrossing_Cert
variable {α : Type} [Enc α]

theorem Eight.SecCrossing_Cert.rAt_polyT : PolyT fun p : FourL × ℕ => rAt p.1 p.2 := by sorry
