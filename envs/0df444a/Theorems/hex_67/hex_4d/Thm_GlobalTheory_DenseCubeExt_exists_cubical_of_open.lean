-- Prove2me | Theorems.hex_67.hex_4d.Thm_GlobalTheory_DenseCubeExt_exists_cubical_of_open
-- name    : GlobalTheory.DenseCubeExt.exists_cubical_of_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:57:33.119128+00:00
-- url     : https://prove2.me/theorems/674d217b-bb35-5db8-b6a0-cb5750728e62
-- title:
--   Dense Cube Ext: exists cubical of open
-- statement:
--   The Dense Cube Ext construction uses the exists cubical of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCubicalRigidifiedExtension.lean#L85-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCubicalRigidifiedExtension.lean#L85-L149

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidifiedCubicalSymmetricExtensionNormalB
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_d3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueGeneratorExtendDenseProOpenStatement
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCubicalRigidifiedExtension
import Theorems.hex_91.hex_58.Thm_GlobalTheory_NormalCubeExt_exists_cubical_of_open
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.DenseCubeExt
open GlobalTheory.CubTransport GlobalTheory.PolExtension GlobalTheory.CechPic
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
variable [IsLocallyNoetherian S] (hS : Geo.Tor.IsNormalScheme S) {U : Scheme.{0}} (j : U ⟶ S)
  [IsPreimmersion j] [Flat j] [IsDominant j] [QuasiCompact j] [Smooth G.hom] [GeometricallyConnected G.hom]
include hS

theorem GlobalTheory.DenseCubeExt.exists_cubical_of_open (L : RigLB G) (t : LB.Gen (Theta G L.L)) (ht : t.IsGen)
    (h : ∀ (T : Over U) (z : T.left) (J), Good L.L z J →
      IsCub (thV t (T := Over.mk (T.hom ≫ j)) z J)) : ∃ c : CubicalStr G L, c.t = t := by sorry
