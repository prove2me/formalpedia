-- Prove2me | Theorems.hex_c0.hex_d3.Thm_IsCadlag_tendsto_nhdsLT_leftLim
-- name    : IsCadlag.tendsto_nhdsLT_leftLim
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:25:40.948821+00:00
-- url     : https://prove2.me/theorems/c0d359a3-dd01-4577-9e0e-6af0fc05e2d7
-- title:
--   Is Cadlag: tendsto nhds LT left Lim
-- statement:
--   The source theorem `IsCadlag.tendsto_nhdsLT_leftLim` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Order/Cadlag.lean#L165-L167

import Definitions.hex_3c.hex_c8.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Cadlag_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Nick Kuhn, Yongxi Lin, Rohit Manokaran, Etienne Marion, Kexing Ying
-/

/-! # Càdlàg functions

This file defines *càdlàg functions*, i.e. right-continuous functions with left limits. These
are for instance a common hypothesis made on stochastic processes.

Using the `to_dual` machinery we also define *càglàd functions* (left-continuous with right limits).

-/


open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

to_dual_name_hint Right Left, Cadlag Caglad

variable {X Y : Type*} [TopologicalSpace X] {f g : X → Y}

section Basic

variable [Preorder X] [TopologicalSpace Y]

/- TODO: Cannot tag this with `fun_prop` because it fails when tagging a lemma
because of `to_dual`. -/

end Basic



variable [LinearOrder X] [TopologicalSpace Y]

-- TODO: tag `leftLim` with `to_dual` to use `to_dual` here.

theorem IsCadlag.tendsto_nhdsLT_leftLim [OrderTopology X] (hf : IsCadlag f) (x : X) :
    Tendsto f (𝓝[<] x) (𝓝 (f.leftLim x)) := by sorry
