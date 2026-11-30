-- Prove2me | Theorems.hex_5b.hex_b8.Thm_GlobalTheory_LatVecPair_cons_eq
-- name    : GlobalTheory.LatVecPair.cons_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:50:05.415234+00:00
-- url     : https://prove2.me/theorems/5bb808c4-5adb-59b5-8fa3-e7e94ab3a1e4
-- title:
--   Lat Vec Pair: cons eq
-- statement:
--   The Lat Vec Pair construction uses the cons eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L171-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L171-L174

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVecPair
variable {E : Type} [Field E] [NumberField E]
omit [NumberField E]

theorem GlobalTheory.LatVecPair.cons_eq {k : ℕ} (c : E) (z : Fin k → E) :
    (Fin.cons c z : Fin (k + 1) → E) = Pi.single 0 c + consZero k z := by sorry
