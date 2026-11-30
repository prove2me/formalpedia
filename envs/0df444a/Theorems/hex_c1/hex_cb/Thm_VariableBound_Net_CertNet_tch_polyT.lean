-- Prove2me | Theorems.hex_c1.hex_cb.Thm_VariableBound_Net_CertNet_tch_polyT
-- name    : VariableBound.Net.CertNet.tch_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T23:09:48.924843+00:00
-- url     : https://prove2.me/theorems/c1cbae96-8487-41ba-b376-98818792e0a0
-- title:
--   Cert Net: tch poly T
-- statement:
--   The list of the objects that touch a node is polynomial-time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/CertNet.lean#L62-L64
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/CertNet.lean#L62-L64

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_84.hex_64.Def_VariableBound_Net_Defs
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Definitions.hex_3e.hex_f5.Def_VariableBound_Net_CertNet
import Theorems.hex_54.hex_c5.Thm_PaddedDescent_F_Mark_Cert_tch_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.tch_polyT


set_option autoImplicit false
section
section
open VariableBound VariableBound.Net VariableBound.Net.CertNet
open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.ParityChecks.CertLib
open PaddedDescent.F.Mark (qv)
variable {α : Type} [Enc α]

theorem VariableBound.Net.CertNet.tch_polyT {g n a : α → ℕ} {D : α → Dat} (hg : PolyT g) (hn : PolyT n) (hD : PolyT D) (ha : PolyT a) :
    PolyT fun x => tch (g x) (n x) (D x) (a x) := by sorry
