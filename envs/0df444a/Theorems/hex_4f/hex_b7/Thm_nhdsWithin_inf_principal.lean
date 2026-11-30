-- Prove2me | Theorems.hex_4f.hex_b7.Thm_nhdsWithin_inf_principal
-- name    : nhdsWithin_inf_principal
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:50:48.81244+00:00
-- url     : https://prove2.me/theorems/4fb70465-02aa-49ed-91ba-14b974743c2c
-- title:
--   nhds Within inf principal
-- statement:
--   The source theorem `nhdsWithin_inf_principal` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L24-L26

import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Regular

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Left and right limits within a set
-/


open Set Filter

open Topology

theorem nhdsWithin_inf_principal {E : Type*} [TopologicalSpace E] (s t : Set E) (x : E) :
    𝓝[s] x ⊓ 𝓟 t = 𝓝[s ∩ t] x := by sorry
