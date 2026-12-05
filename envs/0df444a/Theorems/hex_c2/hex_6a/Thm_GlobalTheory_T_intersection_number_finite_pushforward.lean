-- Prove2me | Theorems.hex_c2.hex_6a.Thm_GlobalTheory_T_intersection_number_finite_pushforward
-- name    : GlobalTheory.T.intersection_number_finite_pushforward
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:23:15.85924+00:00
-- url     : https://prove2.me/theorems/c26a1b3f-e4d4-5b9f-9bdb-9f01ccc47010
-- title:
--   T: intersection number finite pushforward
-- statement:
--   The T construction uses the intersection number finite pushforward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntersectionNumberFinitePushforwardStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntersectionNumberFinitePushforwardStatement.lean#L7-L8

import Mathlib
import Definitions.hex_54.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberFinitePushforward
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberFinitePushforwardStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.intersection_number_finite_pushforward : ∀ (κ : Type) [Field κ] (Z Z' : Scheme.{0}) [IsIntegral Z] [IsIntegral Z'] [Algebra κ Γ(Z, ⊤)] (f : Z' ⟶ Z) [IsFinite f], IsProjOver (strHom κ Z) → topologicalKrullDim Z = 1 → f (genericPoint Z') = genericPoint Z → ∀ N : LB Z, N.IsLB → interNumOn κ f ![N] = (f.residueDegree (genericPoint Z') : ℤ) * interNum κ (structureModule Z) ![N] := by sorry
