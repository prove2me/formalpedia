-- Prove2me | Theorems.hex_61.hex_57.Thm_edist_limUnder_const
-- name    : edist_limUnder_const
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:35:50.00073+00:00
-- url     : https://prove2.me/theorems/61578db1-b0e2-45f8-9abd-555036e81dbf
-- title:
--   edist lim Under const
-- statement:
--   The source theorem `edist_limUnder_const` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L60-L66

import Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
#

-/


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem edist_limUnder_const {T E : Type*} [PseudoEMetricSpace E] [Nonempty E]
    {c : E} {l : Filter T} [l.NeBot] :
    edist (limUnder l fun _ ↦ c) c = 0 := by sorry
