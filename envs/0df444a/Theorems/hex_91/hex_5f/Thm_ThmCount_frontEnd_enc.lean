-- Prove2me | Theorems.hex_91.hex_5f.Thm_ThmCount_frontEnd_enc
-- name    : ThmCount.frontEnd_enc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:09:04.925476+00:00
-- url     : https://prove2.me/theorems/915fe4fc-922d-407b-a672-06dd5b83ddd6
-- title:
--   Thm Count: front End enc
-- statement:
--   The front end maps the plain code of φ to the code of (3, `pad4 φ`), if every clause of φ has at
--   most 3 literals.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/ThmCount/FrontEnd.lean#L59-L61
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/ThmCount/FrontEnd.lean#L59-L61

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_06.hex_ca.Def_ThmCount_Defs
import Definitions.hex_15.hex_fa.Def_Wrap_FrontEnd
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Definitions.hex_61.hex_35.Def_ToTuring_Poly_Decode
import Mathlib.Tactic
import Definitions.hex_1c.hex_ce.Def_ThmCount_FrontEnd
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_31.hex_c0.Thm_Wrap_frontEnd_enc
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
section
open ThmCount
open Groundwork Groundwork.Decode

theorem ThmCount.frontEnd_enc {n : ℕ} {φ : Sat3.CNF n} (hφ : ∀ C ∈ φ, C.length ≤ 3) : frontEnd (Sat3.enc φ) = SatM.enc 3 (Wrap.pad4 φ) := by sorry
