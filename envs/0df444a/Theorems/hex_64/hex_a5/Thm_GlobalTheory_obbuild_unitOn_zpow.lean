-- Prove2me | Theorems.hex_64.hex_a5.Thm_GlobalTheory_obbuild_unitOn_zpow
-- name    : GlobalTheory.obbuild_unitOn_zpow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:39:13.620568+00:00
-- url     : https://prove2.me/theorems/64a5c43c-077e-584f-a5bf-40c7d357fee7
-- title:
--   Global Theory: obbuild unit On zpow
-- statement:
--   The Global Theory construction uses the obbuild unit On zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsThetaObjectOfPolarisedLattice.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsThetaObjectOfPolarisedLattice.lean#L78-L79

import Mathlib
import Definitions.hex_19.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeLineBundleAdjointIffHermFormAdjointStatement
import Definitions.hex_75.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppellHumbertUniformisationRiemannFormStatement
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticTorsionSystemIsGeometricBasisStatement
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueIsMonHomOfLinearMapLatticeAnyDimStatement
import Definitions.hex_d5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormalisedPolarisationStatement
import Definitions.hex_a4.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAppellHumbertFrameOfPulledBiextensionStatement
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalTorusAlgebraic
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectOfPolarisedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory

theorem GlobalTheory.obbuild_unitOn_zpow {R : Type} [CommRing R] (u : Rˣ) (n : ℤ) : unitOn (u ^ n) = unitOn u ^ n := by sorry
