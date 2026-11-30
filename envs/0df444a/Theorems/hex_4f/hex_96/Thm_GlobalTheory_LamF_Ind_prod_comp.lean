-- Prove2me | Theorems.hex_4f.hex_96.Thm_GlobalTheory_LamF_Ind_prod_comp
-- name    : GlobalTheory.LamF.Ind.prod_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:25:37.122263+00:00
-- url     : https://prove2.me/theorems/4f969e24-ff23-5045-a326-65a1096bbe0a
-- title:
--   Ind: prod comp
-- statement:
--   The Ind construction uses the prod comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/EqZeroOfPow.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/EqZeroOfPow.lean#L37-L39

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_47.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PointsSumsEqProducts
import Definitions.hex_28.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMulEquivPointsOfIsGrpPullback
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
noncomputable section
open GlobalTheory GlobalTheory.LamF GlobalTheory.LamF.Ind
open GlobalTheory.SqZero GlobalTheory.LieComb
variable {R : Type} [CommRing R] {S : Scheme.{0}} (f : Sp R ⟶ S)
variable {f} {G : Over S} {G' : Over (Sp R)} [GrpObj G] [GrpObj G'] [IsCommMonObj G]
  [IsCommMonObj G'] {φ : G'.left ⟶ G.left}

theorem GlobalTheory.LamF.Ind.prod_comp {T G₁ : Over S} [GrpObj G₁] [IsCommMonObj G₁] (F : G ⟶ G₁) [IsMonHom F]
    {J : Type} (s : Finset J) (x : J → (T ⟶ G)) : (∏ i ∈ s, x i) ≫ F = ∏ i ∈ s, x i ≫ F := by sorry
