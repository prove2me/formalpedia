-- Prove2me | Theorems.hex_a7.hex_94.Thm_RecursionToBound_count_polyT
-- name    : RecursionToBound.count_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T08:22:50.472474+00:00
-- url     : https://prove2.me/theorems/a794e1d8-9d17-4008-94ed-f3960255ad4c
-- title:
--   Recursion To Bound: count poly T
-- statement:
--   The function of (input, padding string) is polynomial-time, given the certificate of Steps 2 to 4.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Cert/Top.lean#L114-L126
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Cert/Top.lean#L114-L126

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e4.hex_6f.Def_RecursionToBound_Cert_Exponent
import Definitions.hex_60.hex_fc.Def_VariableBound_MainPrinted
import Definitions.hex_aa.hex_8e.Def_StepSparsify_CertWalk
import Definitions.hex_98.hex_9d.Def_CountKSatRate_Cert
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_70.hex_c2.Def_RecursionToBound_Cert_Top
import Theorems.hex_6c.hex_05.Thm_Groundwork_PolyT_count
attribute [local fun_prop] Groundwork.PolyT.count


set_option autoImplicit false
section
section
open RecursionToBound
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F CountKSatRate CountKSatRate.Cert ClauseBound.Alg UniformInK VariableBound SparsificationLemma
variable {α : Type} [Enc α]
variable {Idx : Type} [Enc Idx] (S : Solver Idx)

theorem RecursionToBound.count_polyT (hC : StCertCountD) (hP : S.Poly) (n₁ : ℕ) {pick : U → U × Idx} {num : U × U → ℕ × ℕ} (hpick : PolyT pick) (hnum : PolyT num) : PolyT (count S n₁ pick num) := by sorry
