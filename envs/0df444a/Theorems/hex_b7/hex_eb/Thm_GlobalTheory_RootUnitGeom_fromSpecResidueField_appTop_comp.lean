-- Prove2me | Theorems.hex_b7.hex_eb.Thm_GlobalTheory_RootUnitGeom_fromSpecResidueField_appTop_comp
-- name    : GlobalTheory.RootUnitGeom.fromSpecResidueField_appTop_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:38:44.696552+00:00
-- url     : https://prove2.me/theorems/b7ebd6a6-ed78-5c1d-9f94-44097c5ddf67
-- title:
--   Root Unit Geom: from Spec Residue Field app Top comp
-- statement:
--   The Root Unit Geom construction uses the from Spec Residue Field app Top comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchemeRootOfUnityEqOneOfGeometricPoints.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchemeRootOfUnityEqOneOfGeometricPoints.lean#L30-L36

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

theorem GlobalTheory.RootUnitGeom.fromSpecResidueField_appTop_comp (S : Scheme.{0}) (x : S) :
    (S.fromSpecResidueField x).appTop ≫ (Scheme.ΓSpecIso _).hom = S.evaluation ⊤ x trivial := by sorry
