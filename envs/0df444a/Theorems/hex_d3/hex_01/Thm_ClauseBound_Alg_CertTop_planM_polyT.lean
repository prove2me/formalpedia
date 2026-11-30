-- Prove2me | Theorems.hex_d3.hex_01.Thm_ClauseBound_Alg_CertTop_planM_polyT
-- name    : ClauseBound.Alg.CertTop.planM_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:17:42.155423+00:00
-- url     : https://prove2.me/theorems/d3017829-29c2-406b-9a0c-b7571caef294
-- title:
--   Cert Top: plan M poly T
-- statement:
--   The choice between the clique algorithm and exhaustive counting is polynomial-time in the input.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L189-L194
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L189-L194

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3a.hex_bc.Def_ClauseBound_Alg_Top
import Definitions.hex_36.hex_cf.Def_ClauseBound_Alg_CertCount
import Definitions.hex_b8.hex_d4.Def_PaddedDescent_BrutePad
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_17.hex_83.Def_ClauseBound_Alg_CertTop
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Alg ClauseBound.Alg.CertTop
open Groundwork Groundwork.Prog Groundwork.Prog.Count PaddedDescent PaddedDescent.F ClauseBound.Alg.CertCount CountKSat CountKSat.Poly
variable {α : Type} [Enc α]
variable {Idx : Type} [Enc Idx] (S : Solver Idx)

theorem ClauseBound.Alg.CertTop.planM_polyT (hD : StCertDecM) (hP : S.Poly) {pick : U → U × Idx} (hpick : PolyT pick) : PolyT (planM S pick) := by sorry
