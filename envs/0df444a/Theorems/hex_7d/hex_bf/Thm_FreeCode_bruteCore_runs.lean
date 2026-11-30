-- Prove2me | Theorems.hex_7d.hex_bf.Thm_FreeCode_bruteCore_runs
-- name    : FreeCode.bruteCore_runs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:30:28.915209+00:00
-- url     : https://prove2.me/theorems/7dbf6f2a-355f-4cfb-870b-4e9e09d69bf6
-- title:
--   Free Code: brute Core runs
-- statement:
--   **Exhaustive search**: on (n in unary, φ with numbers as variables) `bruteCore` ends after 2·2^n
--   steps with the bit that says whether φ is satisfiable, on states of size at most 2·(size of the
--   input) + 3n + 12.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FreeCode/Brute.lean#L65-L99
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FreeCode/Brute.lean#L65-L99

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3f.hex_81.Def_FreeCode_Defs
import Definitions.hex_9f.hex_4f.Def_FreeCode_Code
import Definitions.hex_74.hex_a1.Def_FreeCode_ReaderCert
import Definitions.hex_d8.hex_93.Def_FreeCode_Behind
import Definitions.hex_0d.hex_c8.Def_SplitSat_Leaf
import Definitions.hex_8d.hex_43.Def_SplitSat_Sizes
import Definitions.hex_6a.hex_36.Def_SplitSat_Simulate
import Definitions.hex_44.hex_04.Def_ToTuring_Poly_Range
import Definitions.hex_e0.hex_c6.Def_ToTuring_Poly_Basic
import Batteries.Data.Nat.Lemmas
import Mathlib.Tactic
import Definitions.hex_ed.hex_8d.Def_FreeCode_Brute
set_option autoImplicit false
section
section
open FreeCode
open Groundwork Groundwork.Prog Paper SplitSat

theorem FreeCode.bruteCore_runs {n : ℕ} (φ : Sat3.CNF n) : ∃ b : Bool,
    bruteCore.Runs (List.replicate n (), Decode.toN φ) (2 * 2 ^ n) (2 * size ((List.replicate n (), Decode.toN φ) : List Unit × Fml) + 3 * n + 12) b ∧
      (b = true ↔ Sat3.Satisfiable φ) := by sorry
