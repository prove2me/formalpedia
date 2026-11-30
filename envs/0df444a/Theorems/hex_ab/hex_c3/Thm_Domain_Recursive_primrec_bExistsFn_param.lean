-- Prove2me | Theorems.hex_ab.hex_c3.Thm_Domain_Recursive_primrec_bExistsFn_param
-- name    : Domain.Recursive.primrec_bExistsFn_param
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:36:18.141041+00:00
-- url     : https://prove2.me/theorems/abc31fc2-8b52-4089-b5d8-78721c229f87
-- title:
--   Recursive: primrec b Exists Fn param
-- statement:
--   Parametrized variant of `primrec_bExistsFn`: `g` may also depend on an external `param`
--   (e.g. `fuel`) held fixed throughout the search, packed as `t.unpair.1.unpair.1`. Needed once `g`
--   itself is only jointly (not per-fixed-`param`) primitive recursive.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1081-L1097
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1081-L1097

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.primrec_bExistsFn_param {g : ℕ → ℕ} (hg : Nat.Primrec g) :
    Nat.Primrec (fun t => bExistsFn (fun p => g (Nat.pair t.unpair.1.unpair.1 p))
      t.unpair.1.unpair.2 t.unpair.2) := by sorry
