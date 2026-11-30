-- Prove2me | Theorems.hex_7c.hex_91.Thm_GlobalTheory_RootUnitGeom_eq_one_of_pow_eq_one_of_isNilpotent
-- name    : GlobalTheory.RootUnitGeom.eq_one_of_pow_eq_one_of_isNilpotent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:38:44.833447+00:00
-- url     : https://prove2.me/theorems/7c91fa53-98f4-5bcf-b758-20de931c0aa1
-- title:
--   Root Unit Geom: eq one of pow eq one of is Nilpotent
-- statement:
--   The Root Unit Geom construction uses the eq one of pow eq one of is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchemeRootOfUnityEqOneOfGeometricPoints.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchemeRootOfUnityEqOneOfGeometricPoints.lean#L9-L24

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_94.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchemeRootOfUnityEqOneOfGeometricPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.RootUnitGeom

theorem GlobalTheory.RootUnitGeom.eq_one_of_pow_eq_one_of_isNilpotent {A : Type*} [CommRing A] {v : A} {k : ℕ}
    (hk : IsUnit (k : A)) (hv : v ^ k = 1) (hn : IsNilpotent (v - 1)) : v = 1 := by sorry
