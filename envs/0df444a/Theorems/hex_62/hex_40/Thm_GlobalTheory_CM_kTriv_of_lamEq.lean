-- Prove2me | Theorems.hex_62.hex_40.Thm_GlobalTheory_CM_kTriv_of_lamEq
-- name    : GlobalTheory.CM.kTriv_of_lamEq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:46.198639+00:00
-- url     : https://prove2.me/theorems/624004d4-8458-529f-bbfb-b0d59c94ac83
-- title:
--   CM: k Triv of lam Eq
-- statement:
--   The CM construction uses the k Triv of lam Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/KTrivOfLamEq.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/KTrivOfLamEq.lean#L12-L18

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_a8.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKSubgroupTwist
import Definitions.hex_e7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfLamEq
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
open GlobalTheory GlobalTheory.CM

theorem GlobalTheory.CM.kTriv_of_lamEq : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (L L' : LB A.left), L.IsLB → L'.IsLB → LamEq L' (𝟙 A) (𝟙 A) L (𝟙 A) (𝟙 A) → Out.KTriv A L → Out.KTriv A L' := by sorry
