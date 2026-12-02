-- Prove2me | Theorems.hex_9f.hex_ea.Thm_GlobalTheory_T_eq_one_of_tangent_vector_eq_one
-- name    : GlobalTheory.T.eq_one_of_tangent_vector_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:23:25.686207+00:00
-- url     : https://prove2.me/theorems/9fea3f2e-6077-5802-b1fc-e75b293428dc
-- title:
--   T: eq one of tangent vector eq one
-- statement:
--   The T construction uses the eq one of tangent vector eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/EqOneOfTangentVectorEqOneStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/EqOneOfTangentVectorEqOneStatement.lean#L13-L14

import Mathlib
import Definitions.hex_1f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EqOneOfTangentVectorEqOne
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_aa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EqOneOfTangentVectorEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_one_of_tangent_vector_eq_one : ∀ (Ω : Type) [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (S : Scheme.{0}) (s : Sp Ω ⟶ S) (G : Over S) [GrpObj G] (g : Fam s G), IsAlpha p s G g → g (DualNumber Ω) DualNumber.eps = 1 → ∀ (A : Type) [CommRing A] [Algebra Ω A] (a : A), a ^ p = 0 → g A a = 1 := by sorry
