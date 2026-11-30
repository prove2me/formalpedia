-- Prove2me | Theorems.hex_8d.hex_63.Thm_GlobalTheory_EisensteinCongruence_residue_form
-- name    : GlobalTheory.EisensteinCongruence.residue_form
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:30:53.455093+00:00
-- url     : https://prove2.me/theorems/8d632eed-d6d2-5c51-bf0c-ee0c23b5c64b
-- title:
--   Eisenstein Congruence: residue form
-- statement:
--   The Eisenstein Congruence construction uses the residue form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPComplexMultiplicationCongruenceModPr.lean#L97-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPComplexMultiplicationCongruenceModPr.lean#L97-L145

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsWeierstrassPMulOde
import Definitions.hex_d0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuotientEqLinearPowCharOfDerivativeEqZero
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_61.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThreeDistinctRoots
import Definitions.hex_ab.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPComplexMultiplicationCongruenceModPr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.EisensteinCongruence

theorem GlobalTheory.EisensteinCongruence.residue_form {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (g₂ g₃ : k) (A D : k[X])
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (hd : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (h0 : A ≠ 0 ∨ D ≠ 0) (hA : A.natDegree ≤ p) (hD : D.natDegree < p)
    (x y : ℕ → k) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ j, A.eval (x j) = y j * D.eval (x j))
    (hode : (derivative A * D - A * derivative D) ^ 2 * (4 * X ^ 3 - C g₂ * X - C g₃) = 0)
    (hdvd : (4 * X ^ 3 - C g₂ * X - C g₃ : k[X]) ∣
      D * (4 * A ^ 3 - C g₂ * A * D ^ 2 - C g₃ * D ^ 3)) :
    ∃ a c : k, a ≠ 0 ∧ c ≠ 0 ∧ D = C c ∧ A = C c * (C a * X ^ p) ∧
      g₂ = a ^ 2 * g₂ ^ p ∧ g₃ = a ^ 3 * g₃ ^ p := by sorry
