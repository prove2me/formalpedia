-- Prove2me | Theorems.hex_79.hex_5c.Thm_ClauseBound_ParityChecks_CertTopOL_log_polyT
-- name    : ClauseBound.ParityChecks.CertTopOL.log_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:30:39.887765+00:00
-- url     : https://prove2.me/theorems/795cfb7a-de7a-4c41-8bde-7b629b4908f8
-- title:
--   Cert Top OL: log poly T
-- statement:
--   The Cert Top OL construction uses the log poly T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/ParityChecks/CertTopOL.lean#L42-L44
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/ParityChecks/CertTopOL.lean#L42-L44

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9b.hex_0a.Def_ClauseBound_ParityChecks_TopDefs
import Definitions.hex_eb.hex_82.Def_ClauseBound_TopN_Cert
import Definitions.hex_c2.hex_31.Def_ClauseBound_Inst_RecArith
import Definitions.hex_9a.hex_03.Def_ClauseBound_ParityChecks_CertTopOL
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.CertTopOL
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F PaddedDescent.F.CertTop PaddedDescent.F.CertEval CountKSatRate CountKSatRate.Cert ClauseBound.Alg ClauseBound.Alg.CertTop
open ClauseBound.TopN ClauseBound.TopN.Cert ClauseBound.ParityChecks
variable {α : Type} [Enc α]

theorem ClauseBound.ParityChecks.CertTopOL.log_polyT {f : α → ℕ} (hf : PolyT f) : PolyT fun x => Nat.log 2 (f x) := by sorry
