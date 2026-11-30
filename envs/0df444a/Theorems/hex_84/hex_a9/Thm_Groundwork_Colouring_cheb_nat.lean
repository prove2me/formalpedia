-- Prove2me | Theorems.hex_84.hex_a9.Thm_Groundwork_Colouring_cheb_nat
-- name    : Groundwork.Colouring.cheb_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:56:07.275197+00:00
-- url     : https://prove2.me/theorems/84a9e0aa-aad6-41ee-b60e-0143a23611c8
-- title:
--   Colouring: cheb nat
-- statement:
--   Chebyshev from the first two moments, in natural numbers with denominators cleared.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Groundwork/Net/Colouring.lean#L104-L139
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Groundwork/Net/Colouring.lean#L104-L139

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Floor.Semifield
import Definitions.hex_ee.hex_7b.Def_Groundwork_Net_Colouring
set_option autoImplicit false
section
open Finset
open Groundwork Groundwork.Colouring
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "K" => Fintype.card κ
local notation "g" => Fintype.card ι
local notation "N" => (Fintype.card κ ^ Fintype.card ι)

theorem Groundwork.Colouring.cheb_nat {Ω : Type*} [Fintype Ω] (Y : Ω → ℕ) (A m V t s : ℕ)
    (S1 : (∑ χ, Y χ) * A = Fintype.card Ω * m)
    (S2 : (∑ χ, Y χ ^ 2) * A ^ 2 ≤ Fintype.card Ω * m ^ 2 + V) :
    #{χ : Ω | t * m + s ≤ t * (A * Y χ)} * s ^ 2 ≤ t ^ 2 * V := by sorry
