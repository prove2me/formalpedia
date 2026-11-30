-- Prove2me | Theorems.hex_bf.hex_ae.Thm_VariableBound_Net_CertNet_sgE_polyT
-- name    : VariableBound.Net.CertNet.sgE_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T23:41:53.167119+00:00
-- url     : https://prove2.me/theorems/bfae044c-e661-472a-bab0-f3c8e0de4322
-- title:
--   Cert Net: sg E poly T
-- statement:
--   «Counting marks»: the number of marked clauses owned by a is polynomial-time, for g in unary.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/CertNet.lean#L212-L215
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/CertNet.lean#L212-L215

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_84.hex_64.Def_VariableBound_Net_Defs
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Definitions.hex_3e.hex_f5.Def_VariableBound_Net_CertNet
set_option autoImplicit false
section
section
open VariableBound VariableBound.Net VariableBound.Net.CertNet
open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.ParityChecks.CertLib
open PaddedDescent.F.Mark (qv)
variable {α : Type} [Enc α]

theorem VariableBound.Net.CertNet.sgE_polyT {g n a : α → ℕ} {D : α → Dat} {z : α → List Bool} (hg : Unary g) (hn : PolyT n) (hD : PolyT D) (ha : PolyT a) (hz : PolyT z) :
    PolyT fun x => sgE (g x) (n x) (D x) (a x) (z x) := by sorry
