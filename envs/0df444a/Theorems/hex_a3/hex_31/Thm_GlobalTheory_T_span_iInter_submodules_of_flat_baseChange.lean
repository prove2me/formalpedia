-- Prove2me | Theorems.hex_a3.hex_31.Thm_GlobalTheory_T_span_iInter_submodules_of_flat_baseChange
-- name    : GlobalTheory.T.span_iInter_submodules_of_flat_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:31:36.398338+00:00
-- url     : https://prove2.me/theorems/a3315d6b-538a-5fbf-b697-3043e8477073
-- title:
--   T: span i Inter submodules of flat base Change
-- statement:
--   The T construction uses the span i Inter submodules of flat base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanIInterSubmodulesOfFlatBaseChangeStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanIInterSubmodulesOfFlatBaseChangeStatement.lean#L11-L12

import Mathlib
import Definitions.hex_6b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanIInterSubmodulesOfFlatBaseChange
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_12.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanIInterSubmodulesOfFlatBaseChangeStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.span_iInter_submodules_of_flat_baseChange : ∀ (R R₁ K L : Type) [CommRing R] [CommRing R₁] [CommRing K] [CommRing L] [Algebra R R₁] [Algebra R K] [Module.Flat R R₁] (θ : K →+* L) (c : R₁ →+* L), (∀ a : R, θ (algebraMap R K a) = c (algebraMap R R₁ a)) → (∀ (n : ℕ) (u : Fin n → K) (r : Fin n → R₁), ∑ j, c (r j) * θ (u j) = 0 → ∑ j, u j ⊗ₜ[R] r j = 0) → ∀ (J : Type) [Finite J] [Nonempty J] (N : J → Submodule R K), spanBy c (θ '' ⋂ j, (N j : Set K)) = ⋂ j, spanBy c (θ '' (N j : Set K)) := by sorry
