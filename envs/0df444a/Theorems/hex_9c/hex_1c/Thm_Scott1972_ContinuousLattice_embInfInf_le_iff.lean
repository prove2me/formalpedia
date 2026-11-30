-- Prove2me | Theorems.hex_9c.hex_1c.Thm_Scott1972_ContinuousLattice_embInfInf_le_iff
-- name    : Scott1972.ContinuousLattice.embInfInf_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T05:46:51.269805+00:00
-- url     : https://prove2.me/theorems/9c1c0459-8b2a-5009-86f7-d031534967a2
-- title:
--   Continuous Lattice: emb Inf Inf le iff
-- statement:
--   The Continuous Lattice construction uses the emb Inf Inf le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1972/blob/278ba1745b6fb023fc3e9ffe53b7106ce60222c1/Scott1972/ContinuousLattice/FunctionSpaceTower.lean#L673-L679
-- source:
--   https://github.com/catskillsresearch/scott1972/blob/278ba1745b6fb023fc3e9ffe53b7106ce60222c1/Scott1972/ContinuousLattice/FunctionSpaceTower.lean#L673-L679

import Definitions.hex_7d.hex_fa.Def_Scott1972_ContinuousLattice_InverseLimits
import Mathlib.Order.Hom.Basic
import Mathlib.Topology.Homeomorph.Defs
import Definitions.hex_97.hex_12.Def_Scott1972_ContinuousLattice_FunctionSpaceTower
set_option autoImplicit true
open Scott1972 Scott1972.ContinuousLattice
universe u
attribute [instance] CLat.str
variable (D₀ : CLat.{u})
  (j₀ : IsContinuousLatticeProjection D₀.carrier (ScottMap D₀.carrier D₀.carrier))
variable (D₀ : CLat.{u})
  (j₀ : IsContinuousLatticeProjection D₀.carrier (ScottMap D₀.carrier D₀.carrier))

theorem Scott1972.ContinuousLattice.embInfInf_le_iff (x y : DInf D₀ j₀) :
    embInfInf D₀ j₀ x ≤ embInfInf D₀ j₀ y ↔ x ≤ y := by sorry
