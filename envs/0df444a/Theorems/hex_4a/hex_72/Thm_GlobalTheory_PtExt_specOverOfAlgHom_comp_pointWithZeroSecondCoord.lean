-- Prove2me | Theorems.hex_4a.hex_72.Thm_GlobalTheory_PtExt_specOverOfAlgHom_comp_pointWithZeroSecondCoord
-- name    : GlobalTheory.PtExt.specOverOfAlgHom_comp_pointWithZeroSecondCoord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T14:01:49.371035+00:00
-- url     : https://prove2.me/theorems/4a72677d-c689-5ac7-a2f8-bbde2b136cee
-- title:
--   Pt Ext: spec Over Of Alg Hom comp point With Zero Second Coord
-- statement:
--   The Pt Ext construction uses the spec Over Of Alg Hom comp point With Zero Second Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPullbackPrimitiveCrystallineClassEpsPartI.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPullbackPrimitiveCrystallineClassEpsPartI.lean#L37-L39

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveStructureOfPrimitiveDeRhamClassStatement
import Definitions.hex_83.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleOnPointsIsCocycleAndEvalEqStatement
import Definitions.hex_45.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPullbackPrimitiveCrystallineClassEpsPartI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.PtExt
variable {R : Type} [CommRing R]

theorem GlobalTheory.PtExt.specOverOfAlgHom_comp_pointWithZeroSecondCoord {A B : Over (Sp R)} [GrpObj A] [GrpObj B] {D D' : Type} [CommRing D] [Algebra R D] [CommRing D']
    [Algebra R D'] (φ : D →ₐ[R] D') (x : Pt A D) : spOver φ ≫ pt0 B x = pt0 B (spOver φ ≫ x) := by sorry
