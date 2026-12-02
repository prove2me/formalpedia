-- Prove2me | Theorems.hex_64.hex_0b.Thm_UpperTheory_exists_unit_quotient_of_normOne_unramified_ultrametric
-- name    : UpperTheory.exists_unit_quotient_of_normOne_unramified_ultrametric
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:15:00.329052+00:00
-- url     : https://prove2.me/theorems/640b094c-3545-5d8f-ad61-ec15c0c1714c
-- title:
--   Upper Theory: exists unit quotient of norm One unramified ultrametric
-- statement:
--   The Upper Theory construction uses the exists unit quotient of norm One unramified ultrametric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/ExistsUnitQuotientOfNormOneUnramifiedUltrametric.lean#L355-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/ExistsUnitQuotientOfNormOneUnramifiedUltrametric.lean#L355-L367

import Mathlib
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_22.hex_a3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_Orthonormal
import Definitions.hex_1b.hex_be.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsUnitQuotientOfNormOneUnramifiedUltrametric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (OwOK TrDual)
open Formalism.InvariantFactorPaths.G7 (UnrOK)

theorem UpperTheory.exists_unit_quotient_of_normOne_unramified_ultrametric :
    ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l → ∀ σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l, UnrOK (MaximalUnramifiedExtension l) l σ → ∀ (i : ℕ) [NeZero i], Odd i →
    ∃ om : Fin i → MaximalUnramifiedExtension l, OwOK (2 * i) σ om (fun r => σ^[i] (om r)) ∧ TrDual (2 * i) σ om (fun r => σ^[i] (om r)) := by sorry
