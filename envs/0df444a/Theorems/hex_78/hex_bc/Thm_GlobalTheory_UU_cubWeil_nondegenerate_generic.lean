-- Prove2me | Theorems.hex_78.hex_bc.Thm_GlobalTheory_UU_cubWeil_nondegenerate_generic
-- name    : GlobalTheory.UU.cubWeil_nondegenerate_generic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:44:33.760616+00:00
-- url     : https://prove2.me/theorems/78bcc387-55dc-58b6-a84c-8613f9723f0a
-- title:
--   UU: cub Weil nondegenerate generic
-- statement:
--   The UU construction uses the cub Weil nondegenerate generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/CubWeilNondegenerateGeneric.lean#L104-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/CubWeilNondegenerateGeneric.lean#L104-L190

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_2d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOneLeft
import Definitions.hex_7c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionGeometricPointOfField
import Definitions.hex_cc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OverPointsExtOfInjective
import Definitions.hex_0c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MemOfCubWeilOrthogonal
import Definitions.hex_d2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DimEqAbelianPartDimAddTorusRankStatement
import Definitions.hex_d2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFormalTorusPointsSemiAbelianModelStatement
import Definitions.hex_5b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueAbelianPartImageAdicCompletePointStatement
import Definitions.hex_7a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartImageOneMulInvStatement
import Definitions.hex_73.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartImageEqOneIffTorusPointStatement
import Definitions.hex_b6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalWeilPairingEqAbelianPartImageStatement
import Definitions.hex_c0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionLiftAbelianPartFiniteExtensionStatement
import Definitions.hex_5d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilNondegenerateGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU.NondegGen

theorem GlobalTheory.UU.cubWeil_nondegenerate_generic :
    (∀ (k : Type) [Field k] [IsAlgClosed k] (B : Over (Sp k)) [GrpObj B] (g n : ℕ), IsAbelianScheme B → SmoothOfRelativeDimension g B.hom → (n : k) ≠ 0 → Nat.card {x : (𝟙_ (Over (Sp k)) ⟶ B) // x ^ n = 1} = n ^ (2 * g)) → Laws → AllSet fun {V} _ _ _ {_} {_} _ _ s => ∀ (t : Tower s) (a : t.Alg) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing V) F] [Algebra.IsAlgebraic (FractionRing V) F] (N : ℕ), 1 ≤ N → ∀ x : TF (R := V) F ⟶ a.B, x ^ N = 1 → (∀ y : TF (R := V) F ⟶ a.B, y ^ N = 1 → CubWeil a.M.c N x y 1) → x = 1 := by sorry
