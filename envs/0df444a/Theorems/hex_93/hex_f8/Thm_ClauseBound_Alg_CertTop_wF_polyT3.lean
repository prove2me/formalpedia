-- Prove2me | Theorems.hex_93.hex_f8.Thm_ClauseBound_Alg_CertTop_wF_polyT3
-- name    : ClauseBound.Alg.CertTop.wF_polyT3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T22:42:29.110265+00:00
-- url     : https://prove2.me/theorems/93f8fdf6-7141-4bbe-802b-833c87b448e7
-- title:
--   Cert Top: w F poly T3
-- statement:
--   The weight of a group of clauses at a state word, jointly in g, k in unary, the formula and the
--   query.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L72-L75
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L72-L75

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

theorem ClauseBound.Alg.CertTop.wF_polyT3 {g k : α → ℕ} {q : α → Fml × WQ} (hg : PolyT g) (hk : Unary k) (hq : PolyT q) :
    PolyT fun x => wF (g x) (k x) (q x) := by sorry
