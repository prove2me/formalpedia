-- Prove2me | Theorems.hex_4b.hex_2d.Thm_GlobalTheory_T_smoothOfRelativeDimension_groupScheme_of_tests
-- name    : GlobalTheory.T.smoothOfRelativeDimension_groupScheme_of_tests
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:04:20.605045+00:00
-- url     : https://prove2.me/theorems/4b2db715-28fc-5f13-8309-5207d4fc462f
-- title:
--   T: smooth Of Relative Dimension group Scheme of tests
-- statement:
--   The T construction uses the smooth Of Relative Dimension group Scheme of tests property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SmoothOfRelativeDimensionGroupSchemeOfTestsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SmoothOfRelativeDimensionGroupSchemeOfTestsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmoothOfRelativeDimensionGroupSchemeOfTests
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_76.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmoothOfRelativeDimensionGroupSchemeOfTestsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ

theorem GlobalTheory.T.smoothOfRelativeDimension_groupScheme_of_tests : ∀ C : Core, C.HasTests → C.Fib → SmoothOfRelativeDimension C.g C.GG.hom := by sorry
