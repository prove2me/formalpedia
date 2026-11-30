-- Prove2me | Theorems.hex_c1.hex_91.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MultiplicationEtaleTorsion_comp_mulN
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationEtaleTorsion.comp_mulN
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:15:51.739254+00:00
-- url     : https://prove2.me/theorems/c191bdb3-8719-4c59-8a18-0aed6bd5f597
-- title:
--   Multiplication Etale Torsion: comp mul N
-- statement:
--   The Multiplication Etale Torsion construction uses the comp mul N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/AbelianSchemeLaw/MultiplicationEtaleTorsion.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/AbelianSchemeLaw/MultiplicationEtaleTorsion.lean#L59-L63

import Mathlib
import Definitions.hex_45.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Imports
import Definitions.hex_c4.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_MultiplicationEtaleTorsion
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationEtaleTorsion
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
variable {S : Scheme.{0}}

theorem GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationEtaleTorsion.comp_mulN (A : Over S) [GrpObj A] {T : Over S} (x : T ⟶ A) (n : ℕ) :
    x ≫ mulN A n = x ^ n := by sorry
