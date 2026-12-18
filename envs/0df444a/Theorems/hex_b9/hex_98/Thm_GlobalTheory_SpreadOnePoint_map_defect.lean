-- Prove2me | Theorems.hex_b9.hex_98.Thm_GlobalTheory_SpreadOnePoint_map_defect
-- name    : GlobalTheory.SpreadOnePoint.map_defect
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:34:41.344483+00:00
-- url     : https://prove2.me/theorems/b99872a6-57c4-5a60-82ef-90d1b38801cd
-- title:
--   Spread One Point: map defect
-- statement:
--   The Spread One Point construction uses the map defect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantConditionSpreadsFromGeometricPoint.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantConditionSpreadsFromGeometricPoint.lean#L25-L31

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_0b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLieCoordinatesLieMultIff
import Definitions.hex_da.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmTypeEigenMultiplicityOfDensePrimes
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_31.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantConditionSpreadsFromGeometricPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SpreadOnePoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.SpreadOnePoint.map_defect (H : Host E) (p q : ℕ) {R K : Type} [CommRing R] [CommRing K] {n : ℕ}
    (M : 𝓞 E →+* Module.End R (Fin n → R)) (r : R) (f : R →+* K) (M' : 𝓞 E →+* Module.End K (Fin n → K))
    (hM : ∀ a c, f ∘ M a c = M' a (f ∘ c)) (a : 𝓞 E) :
    f (defect H p q M r a) = 2 * f r * LinearMap.trace K _ (M' a) - ((p + q) * f r *
      ((Algebra.intTrace ℤ (𝓞 E) a : ℤ) : K) + (p - q) * ((Algebra.intTrace ℤ (𝓞 E) (H.rt * a) : ℤ) : K)) := by sorry
