-- Prove2me | Theorems.hex_65.hex_5c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DiagonalPowerBalanced_PowTauBalanced_act
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced.PowTauBalanced.act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:56:45.393722+00:00
-- url     : https://prove2.me/theorems/655c07c0-b216-57b0-9c39-824e158ad986
-- title:
--   Pow Tau Balanced: act
-- statement:
--   The Pow Tau Balanced construction uses the act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/DiagonalPowerBalanced.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/DiagonalPowerBalanced.lean#L89-L94

import Mathlib
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_DiagonalPowerBalanced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out

theorem GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced.PowTauBalanced.act (h : PowTauBalanced) : PowTauBalancedAct := by sorry
