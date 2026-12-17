-- Prove2me | Theorems.hex_b1.hex_a5.Thm_GlobalTheory_T_twistedFunctionalEquation_bundle_trivial_abelianPart
-- name    : GlobalTheory.T.twistedFunctionalEquation_bundle_trivial_abelianPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:09:27.780267+00:00
-- url     : https://prove2.me/theorems/b1a5f68a-d11d-50ad-8ffb-25507c7d7099
-- title:
--   T: twisted Functional Equation bundle trivial abelian Part
-- statement:
--   The T construction uses the twisted Functional Equation bundle trivial abelian Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedFunctionalEquationBundleTrivialAbelianParStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedFunctionalEquationBundleTrivialAbelianParStatement.lean#L11-L12

import Mathlib
import Definitions.hex_36.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFunctionalEquationBundleTrivialAbelianPar
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_e0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFunctionalEquationBundleTrivialAbelianParStatement
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_7d.hex_a2.Thm_GlobalTheory_MatchTerm_Cl_shift
import Theorems.hex_5b.hex_8e.Thm_GlobalTheory_UU_ShiftExp_shift
import Theorems.hex_1e.hex_65.Thm_GlobalTheory_ZH_Shift_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedFunctionalEquation_bundle_trivial_abelianPart : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) → ∀ (D : DegData R (maximalIdeal R)), ∀ (a a' : D.toPre.P.A ⟶ D.toPre.P.A) (h h' : D.toPre.X →+ D.toPre.X), EndData D.toPre a a' h h' → ∀ (n j : ℤ) (mu β β' : D.toPre.X), β' = β + shift h h' n j mu → ∃ u₀ : LB.Gen (LB.LinComb D.toPre.P.L (Sum.elim (tφ D.toPre a β') (fun k => (padd D.toPre.P.A (𝟙 _) (toUnit _ ≫ D.toPre.c mu)).left ≫ tφ D.toPre a β k)) (dε n j)), u₀.IsGen := by sorry
