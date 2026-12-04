-- Prove2me | Theorems.hex_b3.hex_b2.Thm_GlobalTheory_CM_CurveFamily_comp_prod
-- name    : GlobalTheory.CM.CurveFamily.comp_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:37:20.954784+00:00
-- url     : https://prove2.me/theorems/b3b2fd9c-02f2-5d67-afa7-a5df7630c32a
-- title:
--   Curve Family: comp prod
-- statement:
--   The Curve Family construction uses the comp prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PrincipalTripleExtendsOfCurveHomomorphisms.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PrincipalTripleExtendsOfCurveHomomorphisms.lean#L20-L22

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
import Definitions.hex_0c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AbelianSchemeSurjectiveOfOntoComplexPointsStatement
import Definitions.hex_fd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPrincipalTripleModelOfIsogenyDedekindStatement
import Definitions.hex_df.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemePowerStatement
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_15.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalTripleExtendsOfCurveHomomorphisms
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_55.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_comp_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.CurveFamily
variable {S : Scheme.{0}}

theorem GlobalTheory.CM.CurveFamily.comp_prod {T B A : Over S} [GrpObj A] [IsCommMonObj A] {I : Type} (s : Finset I) (x : T ⟶ B)
    (f : I → (B ⟶ A)) : x ≫ ∏ i ∈ s, f i = ∏ i ∈ s, x ≫ f i := by sorry
