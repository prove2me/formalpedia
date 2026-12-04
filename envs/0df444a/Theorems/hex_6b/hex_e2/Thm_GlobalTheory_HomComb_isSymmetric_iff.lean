-- Prove2me | Theorems.hex_6b.hex_e2.Thm_GlobalTheory_HomComb_isSymmetric_iff
-- name    : GlobalTheory.HomComb.isSymmetric_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:07.753946+00:00
-- url     : https://prove2.me/theorems/6be28b57-c5d1-59f7-a399-89d886c95174
-- title:
--   Hom Comb: is Symmetric iff
-- statement:
--   The Hom Comb construction uses the is Symmetric iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PullRigIsSymmetric.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PullRigIsSymmetric.lean#L118-L121

import Mathlib
import Definitions.hex_7c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLbHermitian
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalSymmetryTransport
import Definitions.hex_3f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BoxSymIsSymmetry
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RestrictLineBundleSymmetryUnitsEquivIsoApply
import Definitions.hex_d4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsSemiAbelianOfRetract
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NonemptyTorusExtensionOfIsPowGrp
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullRigIsSymmetric
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.HomComb
variable {S : Scheme.{0}} {G A : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
  {J : Type} [Fintype J]
variable (u : J → (A ⟶ G)) [∀ i, IsMonHom (u i)] (δ : J → ℤ)

theorem GlobalTheory.HomComb.isSymmetric_iff (L : RigLB G) : L.IsSymmetric ↔ ∃ sy, BoxCompare.IsCanonSym L.L sy := by sorry
