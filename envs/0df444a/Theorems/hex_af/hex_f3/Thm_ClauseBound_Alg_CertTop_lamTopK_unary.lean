-- Prove2me | Theorems.hex_af.hex_f3.Thm_ClauseBound_Alg_CertTop_lamTopK_unary
-- name    : ClauseBound.Alg.CertTop.lamTopK_unary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T22:45:29.910876+00:00
-- url     : https://prove2.me/theorems/aff3fdde-8097-4b76-82da-a0520fbccbef
-- title:
--   Cert Top: lam Top K unary
-- statement:
--   The label length of the top instance is given in unary if K, g, k and m are.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L126-L129
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L126-L129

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

theorem ClauseBound.Alg.CertTop.lamTopK_unary {K g k m : α → ℕ} (hK : Unary K) (hg : Unary g) (hk : Unary k) (hm : Unary m) :
    Unary fun x => lamTopK (K x) (g x) (k x) (m x) := by sorry
