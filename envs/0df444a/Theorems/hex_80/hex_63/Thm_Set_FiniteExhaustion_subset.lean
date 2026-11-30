-- Prove2me | Theorems.hex_80.hex_63.Thm_Set_FiniteExhaustion_subset
-- name    : Set.FiniteExhaustion.subset
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:17:40.540983+00:00
-- url     : https://prove2.me/theorems/80639087-4448-5fc6-80f2-e028cae1c7d4
-- title:
--   Set Finite Exhaustion: subset
-- statement:
--   The source theorem `Set.FiniteExhaustion.subset` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsovInequality.lean#L38-L41

import Definitions.hex_a7.hex_db.Def_BrownianMotion_Continuity_IsKolmogorovProcess_F000_BM8fd8dc52
import Mathlib.Data.Set.FiniteExhaustion

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

theorem Set.FiniteExhaustion.subset {α : Type*} {s : Set α} (K : FiniteExhaustion s) (n : ℕ) :
    K n ⊆ s := by sorry
