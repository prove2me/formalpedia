-- Prove2me | Theorems.hex_a0.hex_3b.Thm_ClauseBound_Alg_CertTop_links_polyT3
-- name    : ClauseBound.Alg.CertTop.links_polyT3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T22:43:26.810208+00:00
-- url     : https://prove2.me/theorems/a03b0886-1135-41d0-b13c-6c4c70c2111d
-- title:
--   Cert Top: links poly T3
-- statement:
--   The list of the links between two groups, jointly in g, k in unary, the formula and the two
--   groups.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L63-L68
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L63-L68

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

theorem ClauseBound.Alg.CertTop.links_polyT3 {g k : α → ℕ} {φ : α → Fml} {a b : α → ℕ} (hg : PolyT g) (hk : Unary k) (hφ : PolyT φ) (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => links (g x) (k x) (φ x) (a x) (b x) := by sorry
