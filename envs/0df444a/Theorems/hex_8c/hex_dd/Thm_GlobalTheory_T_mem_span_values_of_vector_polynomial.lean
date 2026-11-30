-- Prove2me | Theorems.hex_8c.hex_dd.Thm_GlobalTheory_T_mem_span_values_of_vector_polynomial
-- name    : GlobalTheory.T.mem_span_values_of_vector_polynomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:42:42.928042+00:00
-- url     : https://prove2.me/theorems/8cdd59ab-67fd-51b9-bac1-ae84a6f7df81
-- title:
--   T: mem span values of vector polynomial
-- statement:
--   The T construction uses the mem span values of vector polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/VecPolyMemSpanValuesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/VecPolyMemSpanValuesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_VecPolyMemSpanValues
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_VecPolyMemSpanValuesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_span_values_of_vector_polynomial : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) (Z : ℂ → V) (X : ℕ → V) (ν : Fin n → ℂ), Function.Injective ν → (∀ s : ℂ, Z s = ∑ j ∈ Finset.range n, s ^ j • X j) → (∀ j, j < n → X j ∈ Submodule.span ℂ (Set.range fun i => Z (ν i))) ∧ ∀ s : ℂ, Z s ∈ Submodule.span ℂ (Set.range fun i => Z (ν i)) := by sorry
