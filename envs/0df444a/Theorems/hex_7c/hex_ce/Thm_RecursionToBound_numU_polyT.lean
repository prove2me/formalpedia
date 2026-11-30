-- Prove2me | Theorems.hex_7c.hex_ce.Thm_RecursionToBound_numU_polyT
-- name    : RecursionToBound.numU_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T08:13:46.421095+00:00
-- url     : https://prove2.me/theorems/7cce354a-bf3d-4ccd-914d-ea6bfde9f2d1
-- title:
--   Recursion To Bound: num U poly T
-- statement:
--   The number in [e, 2e] for the level picked is polynomial-time in the input: its argument is (ℓ,
--   K_ℓ) in unary, and K is given in unary for a polynomial-time solver.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Cert/Exponent.lean#L225-L227
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Cert/Exponent.lean#L225-L227

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4d.hex_c8.Def_RecursionToBound_Cert_Thresholds
import Definitions.hex_bb.hex_a8.Def_VariableBound_Cert_Top
import Definitions.hex_fa.hex_0f.Def_VariableBound_Net_CertEv
import Definitions.hex_4b.hex_5b.Def_UniformInK_Cert_Top
import Definitions.hex_eb.hex_82.Def_ClauseBound_TopN_Cert
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_16.hex_be.Def_PaddedDescent_F_CertEval
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_e4.hex_6f.Def_RecursionToBound_Cert_Exponent
set_option autoImplicit false
section
section
open RecursionToBound
open Groundwork Groundwork.Prog PaddedDescent PaddedDescent.F PaddedDescent.F.CertEval CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.TopN.Cert ClauseBound.ParityChecks UniformInK UniformInK.CertTop VariableBound VariableBound.Net VariableBound.Net.CertEv VariableBound.CertTop SparsificationLemma
variable {α : Type} [Enc α]
variable {Idx : Type} [Enc Idx] (S : Solver Idx)

theorem RecursionToBound.numU_polyT (hP : S.Poly) {pick : U → U × Idx} {num : U × U → ℕ × ℕ} (hpick : PolyT pick) (hnum : PolyT num) : PolyT (numU S pick num) := by sorry
