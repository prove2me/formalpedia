-- Prove2me | Theorems.hex_b6.hex_ba.Thm_GlobalTheory_TraceBinom_trace_add_algebraMap_pow
-- name    : GlobalTheory.TraceBinom.trace_add_algebraMap_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:05:28.881282+00:00
-- url     : https://prove2.me/theorems/b6baa4e6-048c-5008-ae95-70614e3c3120
-- title:
--   Trace Binom: trace add algebra Map pow
-- statement:
--   The Trace Binom construction uses the trace add algebra Map pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdShiftedCyclicWordExpansion.lean#L49-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdShiftedCyclicWordExpansion.lean#L49-L66

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdShiftedCyclicWordExpansion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TraceBinom
variable {R : Type} [Ring R] {n : ℕ}

theorem GlobalTheory.TraceBinom.trace_add_algebraMap_pow [Algebra ℂ R] (M : Matrix (Fin n) (Fin n) R) (c : ℂ) (k : ℕ) :
    trace ((M + algebraMap ℂ (Matrix (Fin n) (Fin n) R) c) ^ (k + 1)) =
      algebraMap ℂ R (c ^ (k + 1) * n) + ∑ j ∈ range (k + 1),
        algebraMap ℂ R (((k + 1).choose (j + 1) : ℂ) * c ^ (k - j)) * trace (M ^ (j + 1)) := by sorry
