-- Prove2me | Theorems.hex_96.hex_1d.Thm_Asymptotics_IsEquivalent_rpow_of_nonneg
-- name    : Asymptotics.IsEquivalent.rpow_of_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:01:26.56099+00:00
-- url     : https://prove2.me/theorems/961ddcfd-be87-421d-a9d6-1b5b62425161
-- title:
--   Asymptotics Is Equivalent: rpow of nonneg
-- statement:
--   The source theorem `Asymptotics.IsEquivalent.rpow_of_nonneg` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsovInequality.lean#L24-L36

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

protected theorem Asymptotics.IsEquivalent.rpow_of_nonneg {α : Type*}
    {t u : α → ℝ} (hu : 0 ≤ u) {l : Filter α} (h : t ~[l] u) {r : ℝ} :
    t ^ r ~[l] u ^ r := by sorry
