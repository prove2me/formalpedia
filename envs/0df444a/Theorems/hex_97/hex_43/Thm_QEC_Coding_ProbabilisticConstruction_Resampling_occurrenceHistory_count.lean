-- Prove2me | Theorems.hex_97.hex_43.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_occurrenceHistory_count
-- name    : QEC.Coding.ProbabilisticConstruction.Resampling.occurrenceHistory_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-09T19:25:56.0702+00:00
-- url     : https://prove2.me/theorems/9743dcf0-e3d1-46ae-a890-e82d0bc105c4
-- title:
--   Resampling: occurrence History count
-- statement:
--   The Resampling construction uses the occurrence History count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ProbabilisticConstruction/Resampling/OccurrenceCounting.lean#L59-L68
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ProbabilisticConstruction/Resampling/OccurrenceCounting.lean#L59-L68

import Definitions.hex_10.hex_8b.Def_QEC_Coding_ProbabilisticConstruction_Resampling_TreeProbability
import Mathlib.Data.Fintype.Fin
import Definitions.hex_6f.hex_14.Def_QEC_Coding_ProbabilisticConstruction_Resampling_OccurrenceCounting
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProbabilisticConstruction QEC.Coding.ProbabilisticConstruction.Resampling
open scoped BigOperators
variable {I V : Type*} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V]
variable {X : V → Type*} [∀ v, MeasurableSpace (X v)]
variable (vars : I → Finset V) (bad : ∀ i, Set (∀ v : vars i, X v))
variable [∀ i, DecidablePred (· ∈ bad i)]

theorem QEC.Coding.ProbabilisticConstruction.Resampling.occurrenceHistory_count (R : Table (X := X)) (n : ℕ) (i : I)
    (hi : selected vars bad R n = some i) :
    (occurrenceHistory vars bad R n i hi).count i = prefixCount vars bad R n i := by sorry
