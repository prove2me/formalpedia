-- Prove2me | Theorems.hex_90.hex_57.Thm_WidthK_Prog_polyT_pickK
-- name    : WidthK.Prog.polyT_pickK
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T19:34:36.009638+00:00
-- url     : https://prove2.me/theorems/90576dbb-9b9a-4239-b70e-aa510a46d128
-- title:
--   Prog: poly T pick K
-- statement:
--   The choice of the heart and its petals at a node is polynomial-time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsifyWidthK/Poly/Sparsify.lean#L58-L59
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsifyWidthK/Poly/Sparsify.lean#L58-L59

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9f.hex_43.Def_SparsifyWidthK_Interfaces
import Definitions.hex_a7.hex_41.Def_SparsifyWidthK_Poly_Sparsify
set_option autoImplicit false
section
section
open WidthK WidthK.Prog
open Groundwork Groundwork.Sparsify
variable {α : Type} [Enc α]

theorem WidthK.Prog.polyT_pickK (θ : ℕ → ℕ) (k : ℕ) {s : α → PFml} (hs : PolyT s) : PolyT fun x => pickK θ k (s x) := by sorry
