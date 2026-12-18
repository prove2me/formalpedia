-- Prove2me | Theorems.hex_ca.hex_ac.Thm_GlobalTheory_SpreadOnePoint_eq_zero_of_map
-- name    : GlobalTheory.SpreadOnePoint.eq_zero_of_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:33:54.834756+00:00
-- url     : https://prove2.me/theorems/caac4eb8-96cb-59ac-ba55-10e4d9682b52
-- title:
--   Spread One Point: eq zero of map
-- statement:
--   The Spread One Point construction uses the eq zero of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantConditionSpreadsFromGeometricPoint.lean#L33-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantConditionSpreadsFromGeometricPoint.lean#L33-L64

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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.SpreadOnePoint.eq_zero_of_map (H : Host E) (p q : ℕ) {R : Type} [CommRing R] [IsDomain R] (hQ : ℚ →+* R) {n : ℕ}
    (M : 𝓞 E →+* Module.End R (Fin n → R))
    (hM : ∀ (K : Type) [Field K] (f : R →+* K), ∃ M' : 𝓞 E →+* Module.End K (Fin n → K), ∀ a c, f ∘ M a c = M' a (f ∘ c))
    (r : R) (hr : r ^ 2 = -(H.d : R)) (a : 𝓞 E) {K : Type} [Field K] (f : R →+* K)
    (hf : f (defect H p q M r a) = 0) : defect H p q M r a = 0 := by sorry
