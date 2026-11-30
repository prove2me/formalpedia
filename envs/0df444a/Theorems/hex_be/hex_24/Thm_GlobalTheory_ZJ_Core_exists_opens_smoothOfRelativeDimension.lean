-- Prove2me | Theorems.hex_be.hex_24.Thm_GlobalTheory_ZJ_Core_exists_opens_smoothOfRelativeDimension
-- name    : GlobalTheory.ZJ.Core.exists_opens_smoothOfRelativeDimension
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:33:28.857674+00:00
-- url     : https://prove2.me/theorems/be24ead7-afc3-5255-bec7-f2cb6197dc2e
-- title:
--   Core: exists opens smooth Of Relative Dimension
-- statement:
--   The Core construction uses the exists opens smooth Of Relative Dimension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SmoothOfRelativeDimensionGroupSchemeOfTests.lean#L54-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SmoothOfRelativeDimensionGroupSchemeOfTests.lean#L54-L132

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_d5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOpensEtaleOfUniqueClassicalPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_78.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicPropertiesStatement
import Definitions.hex_6f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoordReducedFibreClosedPointStatement
import Definitions.hex_bf.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QuasiFiniteAtAffineSpaceHomOfVectorOfCoordStatement
import Definitions.hex_cb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsDominantHomOfVectorOfQuasiFiniteAtStatement
import Definitions.hex_f7.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointEqOfReductionCoordsStatement
import Definitions.hex_b1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmoothOfRelativeDimensionGroupSchemeOfTests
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
set_option backward.isDefEq.respectTransparency false
open GlobalTheory
open GlobalTheory.ZJ

theorem GlobalTheory.ZJ.Core.exists_opens_smoothOfRelativeDimension (C : Core) (hT : C.HasTests) (hF : C.Fib)
    (w : C.G.toScheme) (hc : IsClosed ({w} : Set C.G.toScheme)) :
    ∃ V : C.G.toScheme.Opens, w ∈ V ∧ SmoothOfRelativeDimension C.g (V.ι ≫ C.GG.hom) := by sorry
