-- Prove2me | Theorems.hex_c8.hex_60.Thm_GlobalTheory_ThetaValueIdentityCompare_comparison
-- name    : GlobalTheory.ThetaValueIdentityCompare.comparison
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:28:10.097199+00:00
-- url     : https://prove2.me/theorems/c8606e6e-fcfd-55e8-a9f6-3caa85c90761
-- title:
--   Theta Value Identity Compare: comparison
-- statement:
--   The Theta Value Identity Compare construction uses the comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FirstFormIffSecondForm.lean#L266-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FirstFormIffSecondForm.lean#L266-L271

import Mathlib
import Definitions.hex_e3.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HarmonicValueSplitOfExtension
import Definitions.hex_bb.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ThetaValueRamifiedExtension
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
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
open GlobalTheory GlobalTheory.ThetaValueIdentityCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaValueRamifiedExtension
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.ThetaValueIdentityCompare.comparison :
    (∀ R : Comparison₂, FirstForm R ↔ SecondForm R) ∧
    (HarmonicValueAfterExtension ↔ SecondForm trivialTieCondition) ∧ (ThetaValueIdentity ↔ FirstForm fullTie) ∧
    (ThetaValueIdentity → HarmonicValueAfterExtension) ∧ (HarmonicValueAfterExtension → HarmonicValueAtIntegralPoint) := by sorry
