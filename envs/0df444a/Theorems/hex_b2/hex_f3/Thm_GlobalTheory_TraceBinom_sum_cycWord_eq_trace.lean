-- Prove2me | Theorems.hex_b2.hex_f3.Thm_GlobalTheory_TraceBinom_sum_cycWord_eq_trace
-- name    : GlobalTheory.TraceBinom.sum_cycWord_eq_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:16:27.78543+00:00
-- url     : https://prove2.me/theorems/b2f38725-b8dc-421d-b254-bc5dbfc64dfe
-- title:
--   Trace Binom: sum cyc Word eq trace
-- statement:
--   The Trace Binom construction uses the sum cyc Word eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdShiftedCyclicWordExpansion.lean#L28-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdShiftedCyclicWordExpansion.lean#L28-L47

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdShiftedCyclicWordExpansion
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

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

theorem GlobalTheory.TraceBinom.sum_cycWord_eq_trace (M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    ∑ a : Fin (k + 1) → Fin n, ((cycWord a).map fun p => M p.1 p.2).prod = trace (M ^ (k + 1)) := by sorry
