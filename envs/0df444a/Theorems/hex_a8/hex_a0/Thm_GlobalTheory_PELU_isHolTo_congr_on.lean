-- Prove2me | Theorems.hex_a8.hex_a0.Thm_GlobalTheory_PELU_isHolTo_congr_on
-- name    : GlobalTheory.PELU.isHolTo_congr_on
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:47:18.526528+00:00
-- url     : https://prove2.me/theorems/a8a01340-9726-5587-86c1-07afc85dadff
-- title:
--   PELU: is Hol To congr on
-- statement:
--   The PELU construction uses the is Hol To congr on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexUniformisationOfComplexBaseChange.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexUniformisationOfComplexBaseChange.lean#L15-L27

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_2b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationAtCorrespondOfCartesianStatement
import Definitions.hex_5a.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolToBaseChangeComplexIffStatement
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_6e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationOfComplexBaseChange
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PELU
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix

theorem GlobalTheory.PELU.isHolTo_congr_on {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {X : Scheme.{0}} {B : Set V}
    {y y' : V → (Sp ℂ ⟶ X)} (h : ∀ b ∈ B, y b = y' b) : IsHolTo B y ↔ IsHolTo B y' := by sorry
