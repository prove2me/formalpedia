-- Prove2me | Theorems.hex_8c.hex_50.Thm_GlobalTheory_AbTan_Transl_unit_w
-- name    : GlobalTheory.AbTan.Transl.unit_w
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:20.132201+00:00
-- url     : https://prove2.me/theorems/8c50a7a7-3375-58a8-8a4d-f00fdc1d9e10
-- title:
--   Transl: unit w
-- statement:
--   The Transl construction uses the unit w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslationSqZeroPointsUnitToPoint.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslationSqZeroPointsUnitToPoint.lean#L87-L90

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HopfLaurent
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_6f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslationSqZeroPointsUnitToPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh GlobalTheory.AbTan
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AbTan GlobalTheory.AbTan.Transl
variable {R : Type} [CommRing R]

theorem GlobalTheory.AbTan.Transl.unit_w (A : Over (Sp R)) [GrpObj A] (B : Type) [CommRing B] [Algebra R B] :
    unitPt A B ≫ A.hom = spMap (algebraMap R B) := by sorry
