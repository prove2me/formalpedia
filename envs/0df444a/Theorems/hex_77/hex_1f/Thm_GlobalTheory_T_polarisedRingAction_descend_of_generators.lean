-- Prove2me | Theorems.hex_77.hex_1f.Thm_GlobalTheory_T_polarisedRingAction_descend_of_generators
-- name    : GlobalTheory.T.polarisedRingAction_descend_of_generators
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:30:12.143156+00:00
-- url     : https://prove2.me/theorems/771f3280-d903-5d34-8d29-dba325bbcca3
-- title:
--   T: polarised Ring Action descend of generators
-- statement:
--   The T construction uses the polarised Ring Action descend of generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PolarisedRingActionDescendOfGeneratorsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PolarisedRingActionDescendOfGeneratorsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedRingActionDescendOfGenerators
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQkPullEquiv
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_24.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedRingActionDescendOfGeneratorsStatement
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polarisedRingAction_descend_of_generators : ∀ (O : Type) [CommRing O] [StarRing O] (J : Type) (gen : J → O), Subring.closure (Set.range gen) = ⊤ → ∀ (K₀ K : Type) [Field K₀] [Field K] (i : K₀ →+* K) (P₀ : PolAV (Sp K₀)) (P : PolAV (Sp K)) (Φ : P.A.left ⟶ P₀.A.left), IsGrpPullback P.A P₀.A (spMap i) Φ → LBIso P.L (P₀.L.pull Φ) → ∀ (oa : P.OAct O) (a₀ : J → (P₀.A ⟶ P₀.A)), (∀ j, (oa.act (gen j)).left ≫ Φ = Φ ≫ (a₀ j).left) → ∃ oa₀ : P₀.OAct O, ∀ c, (oa.act c).left ≫ Φ = Φ ≫ (oa₀.act c).left := by sorry
