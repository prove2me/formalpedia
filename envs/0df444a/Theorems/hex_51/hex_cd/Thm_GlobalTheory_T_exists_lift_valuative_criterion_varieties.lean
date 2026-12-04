-- Prove2me | Theorems.hex_51.hex_cd.Thm_GlobalTheory_T_exists_lift_valuative_criterion_varieties
-- name    : GlobalTheory.T.exists_lift_valuative_criterion_varieties
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:08:26.973411+00:00
-- url     : https://prove2.me/theorems/51cd7fdd-1b4c-5ea8-9ff4-20e89af1f928
-- title:
--   T: exists lift valuative criterion varieties
-- statement:
--   The T construction uses the exists lift valuative criterion varieties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftValuativeCriterionVarietiesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftValuativeCriterionVarietiesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_6d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftValuativeCriterionVarieties
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_ac.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftValuativeCriterionVarietiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_lift_valuative_criterion_varieties : ∀ (F : Type) [Field F] (X Y : Var F) (f : Y.X ⟶ X.X), f ≫ X.str = Y.str → ∀ (K : Type) [Field K] (V : ValuationSubring K) (v₁ : Sp V ⟶ Y.X) (q₂ : Sp K ⟶ Y.X), q₂ ≫ f = spMap (algebraMap V K) ≫ v₁ ≫ f → ∃ v₂ : Sp V ⟶ Y.X, spMap (algebraMap V K) ≫ v₂ = q₂ ∧ v₂ ≫ f = v₁ ≫ f := by sorry
