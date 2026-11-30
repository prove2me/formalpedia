-- Prove2me | Theorems.hex_9d.hex_18.Thm_GlobalTheory_T_number_field_lattice_clears_denominator
-- name    : GlobalTheory.T.number_field_lattice_clears_denominator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:33:36.632473+00:00
-- url     : https://prove2.me/theorems/9d18e7da-c048-409a-9fa5-85ef6bfd7480
-- title:
--   T: number field lattice clears denominator
-- statement:
--   The T construction uses the number field lattice clears denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NumberFieldLatticeClearsDenominatorStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NumberFieldLatticeClearsDenominatorStatement.lean#L7-L8

import Mathlib
import Definitions.hex_83.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumberFieldLatticeClearsDenominator
import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_26.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumberFieldLatticeClearsDenominatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.number_field_lattice_clears_denominator : ∀ {K : Type} [Field K] [NumberField K] {m : ℕ} (L : Submodule (𝓞 K) (Fin m → K)), Submodule.span K (L : Set (Fin m → K)) = ⊤ → ∀ x : Fin m → K, ∃ d : 𝓞 K, d ≠ 0 ∧ d • x ∈ L := by sorry
