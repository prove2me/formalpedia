-- Prove2me | Theorems.hex_8a.hex_c5.Thm_GlobalTheory_T_complexUniformisation_of_complexBaseChange
-- name    : GlobalTheory.T.complexUniformisation_of_complexBaseChange
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:39:37.858784+00:00
-- url     : https://prove2.me/theorems/8ac59249-3569-5d46-bab5-57630fb079b9
-- title:
--   T: complex Uniformisation of complex Base Change
-- statement:
--   The T construction uses the complex Uniformisation of complex Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexUniformisationOfComplexBaseChangeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexUniformisationOfComplexBaseChangeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationOfComplexBaseChange
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_4b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationOfComplexBaseChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.complexUniformisation_of_complexBaseChange : ∀ (O : Type) [Ring O] (bar : O → O) (g : ℕ) (ρ : O →+* Matrix (Fin g) (Fin g) ℂ) (R : Type) [CommRing R] (σ : R →+* ℂ) (Λ : Type) (F : Fam R O Λ g) (N : ℕ) (C : ∀ D' : PLat O bar, (Λ → D'.La) → Prop) (F' : Fam ℂ O Λ g), IsBC F' F σ → Nonempty (Unif F' (RingHom.id ℂ) ρ N C) → Nonempty (Unif F σ ρ N C) := by sorry
