-- Prove2me | Theorems.hex_85.hex_4b.Thm_GlobalTheory_T_mirabolicConjInvariant_eq_sum_induced_derivatives
-- name    : GlobalTheory.T.mirabolicConjInvariant_eq_sum_induced_derivatives
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:44:06.373125+00:00
-- url     : https://prove2.me/theorems/854b4de3-1e11-51d5-8c97-ecbf73f13df3
-- title:
--   T: mirabolic Conj Invariant eq sum induced derivatives
-- statement:
--   The T construction uses the mirabolic Conj Invariant eq sum induced derivatives property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicConjInvariantEqSumInducedDerivativesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicConjInvariantEqSumInducedDerivativesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_07.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicConjInvariantEqSumInducedDerivatives
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_66.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicConjInvariantEqSumInducedDerivativesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mirabolicConjInvariant_eq_sum_induced_derivatives : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) , ψ ≠ 1 → ∀ (n : ℕ) (F : Gn g n → ℂ), 1 ≤ n → IsMirClass F → ∀ p : Gn g n, InMir (p : Mt g n) → F p = ∑ i ∈ Finset.range n, indR ψ i n (der ψ i F) p := by sorry
