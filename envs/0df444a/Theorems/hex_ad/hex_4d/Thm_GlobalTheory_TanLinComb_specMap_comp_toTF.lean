-- Prove2me | Theorems.hex_ad.hex_4d.Thm_GlobalTheory_TanLinComb_specMap_comp_toTF
-- name    : GlobalTheory.TanLinComb.specMap_comp_toTF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:40:18.49356+00:00
-- url     : https://prove2.me/theorems/ad4d518b-9b0a-51ae-8b64-d56075c352d7
-- title:
--   Tan Lin Comb: spec Map comp to TF
-- statement:
--   The Tan Lin Comb construction uses the spec Map comp to TF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorOfDualPointAdditiveLieComb.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorOfDualPointAdditiveLieComb.lean#L58-L63

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_3d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLieBasisOfHolUnif
import Definitions.hex_31.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorOfDualPointAdditiveLieComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.TanLinComb
variable {R : Type} [CommRing R] [IsDomain R] [Algebra (FractionRing R) ℂ]
variable {P P' P'' : Type} [CommRing P] [Algebra ℂ P] [CommRing P'] [Algebra ℂ P'] [CommRing P''] [Algebra ℂ P'']

theorem GlobalTheory.TanLinComb.specMap_comp_toTF (f : P →ₐ[ℂ] P') : mapP (R := R) f ≫ toTF P = toTF P' := by sorry
