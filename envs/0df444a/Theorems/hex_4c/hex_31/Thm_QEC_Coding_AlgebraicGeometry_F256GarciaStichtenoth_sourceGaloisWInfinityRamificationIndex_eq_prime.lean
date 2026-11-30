-- Prove2me | Theorems.hex_4c.hex_31.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceGaloisWInfinityRamificationIndex_eq_prime
-- name    : QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWInfinityRamificationIndex_eq_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T20:59:02.787206+00:00
-- url     : https://prove2.me/theorems/4c31307d-93af-42b8-8d6f-681f775a4739
-- title:
--   F256 Garcia Stichtenoth: source Galois WInfinity Ramification Index eq prime
-- statement:
--   The common infinity-fibre ramification index is the ramification index of
--   each genuine upper prime in that fibre.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/SourceGaloisWFibres.lean#L370-L387
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/SourceGaloisWFibres.lean#L370-L387

import Definitions.hex_11.hex_8f.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceGaloisSelectedPlaces
import Definitions.hex_2f.hex_e3.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceGaloisWClosurePlaces
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Valuation.AlgebraInstances
import Definitions.hex_b5.hex_1c.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceGaloisWFibres
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
attribute [local instance 2000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceValuationRingBaseModule
attribute [local instance 2000] sourceGaloisWPlaceValuationRingBaseModule
attribute [local instance 2000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceValuationRingBaseFaithfulSMul
attribute [local instance 2000] sourceGaloisWPlaceValuationRingBaseFaithfulSMul
attribute [local instance 3000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureAlgebra
attribute [local instance 3000] sourceGaloisWClosureFieldClosureAlgebra
attribute [local instance 3000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureSMul
attribute [local instance 3000] sourceGaloisWClosureFieldClosureSMul
attribute [local instance 3000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureModule
attribute [local instance 3000] sourceGaloisWClosureFieldClosureModule
attribute [local instance 3000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureFree
attribute [local instance 3000] sourceGaloisWClosureFieldClosureFree
attribute [local instance 3000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldBaseFree
attribute [local instance 3000] sourceGaloisWClosureFieldBaseFree
attribute [local instance 3000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureFaithfulSMul
attribute [local instance 3000] sourceGaloisWClosureFieldClosureFaithfulSMul
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureScalarTower
attribute [local instance] sourceGaloisWClosureFieldClosureScalarTower
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureTorsionFree
attribute [local instance] sourceGaloisWClosureFieldClosureTorsionFree
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureFiniteDimensional
attribute [local instance] sourceGaloisWClosureFieldClosureFiniteDimensional
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureIsGalois
attribute [local instance] sourceGaloisWClosureFieldClosureIsGalois
attribute [local instance 2000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceValuationRingClosureAlgebra
attribute [local instance 2000] sourceGaloisWPlaceValuationRingClosureAlgebra
attribute [local instance 2000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceValuationRingClosureSMul
attribute [local instance 2000] sourceGaloisWPlaceValuationRingClosureSMul
attribute [local instance 2000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceValuationRingClosureModule
attribute [local instance 2000] sourceGaloisWPlaceValuationRingClosureModule
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceBaseScalarTower
attribute [local instance] sourceGaloisWPlaceBaseScalarTower
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureFractionTower
attribute [local instance] sourceGaloisWPlaceIntegralClosureFractionTower
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWRelativeGalFinite
attribute [local instance] sourceGaloisWRelativeGalFinite
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureTorsionFree
attribute [local instance] sourceGaloisWPlaceIntegralClosureTorsionFree
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureFaithfulSMul
attribute [local instance] sourceGaloisWPlaceIntegralClosureFaithfulSMul
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureFinite
attribute [local instance] sourceGaloisWPlaceIntegralClosureFinite
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureIsFractionRing
attribute [local instance] sourceGaloisWPlaceIntegralClosureIsFractionRing
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureIsDedekind
attribute [local instance] sourceGaloisWPlaceIntegralClosureIsDedekind
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureAction
attribute [local instance] sourceGaloisWPlaceIntegralClosureAction
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureIsGaloisGroup
attribute [local instance] sourceGaloisWPlaceIntegralClosureIsGaloisGroup

theorem QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWInfinityRamificationIndex_eq_prime (m : ℕ)
    (P : SourceGaloisWInfinityPrime m) :
    sourceGaloisWInfinityRamificationIndex m =
      (IsLocalRing.maximalIdeal
        (sourceGaloisWClosureInfinityPlace m).valuationRing).ramificationIdx' P.1 := by sorry
