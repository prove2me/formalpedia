-- Prove2me | Theorems.hex_96.hex_ba.Thm_ClauseBound_Alg_CertLevel_totalG_polyT
-- name    : ClauseBound.Alg.CertLevel.totalG_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:01:37.098486+00:00
-- url     : https://prove2.me/theorems/96bac2b4-9a9d-4d48-8e74-943bd2c079c1
-- title:
--   Cert Level: total G poly T
-- statement:
--   The total U of the network of a pattern.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertLevel.lean#L143-L152
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertLevel.lean#L143-L152

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cc.Def_ClauseBound_Alg_Interfaces
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_1a.hex_22.Def_ToTuring_Poly_Digits
import Definitions.hex_6c.hex_c5.Def_ClauseBound_Alg_CertLevel
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Alg ClauseBound.Alg.CertLevel
open Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F
variable {α : Type} [Enc α] {P : PiecesF}
variable (hP : P.Keeps)
include hP

theorem ClauseBound.Alg.CertLevel.totalG_polyT {tr : α → Bool} {s : α → Step} {l : α → U} {y : α → ℕ} (ht : PolyT tr) (hs : PolyT s) (hl : PolyT l) (hy : PolyT y) :
    PolyT fun x => totalG P (s x).p (s x).d (tr x) (s x).h (l x).length (y x) := by sorry
