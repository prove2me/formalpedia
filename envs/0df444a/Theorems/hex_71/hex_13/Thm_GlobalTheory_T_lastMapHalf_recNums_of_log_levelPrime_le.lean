-- Prove2me | Theorems.hex_71.hex_13.Thm_GlobalTheory_T_lastMapHalf_recNums_of_log_levelPrime_le
-- name    : GlobalTheory.T.lastMapHalf_recNums_of_log_levelPrime_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:41:08.300483+00:00
-- url     : https://prove2.me/theorems/7113afe0-16d0-5444-a06a-3989e872d37b
-- title:
--   T: last Map Half rec Nums of log level Prime le
-- statement:
--   The T construction uses the last Map Half rec Nums of log level Prime le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastMapHalfRecNumsOfLogLevelPrimeLeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastMapHalfRecNumsOfLogLevelPrimeLeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_80.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapHalfRecNumsOfLogLevelPrimeLe
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_ed.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapHalfRecNumsOfLogLevelPrimeLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lastMapHalf_recNums_of_log_levelPrime_le : ∀ (CY CT : ℝ) (N : NumDatum) (X : Fields) (Pr : Primes X) (W : Wts X Pr.Word N.R) (pl : RPl N.R ≃ X.Tau) (u : Pr.Word) (δ : Code N) (J : Type) [Fintype J] (eJ : J ≃ Fin N.R.m) (R : RecNums J (RPl N.R)), WeightTie N W pl u δ → Sizes Pr W N.sc.a → GlobalTheory.Core.Ht2.SizeRowsS CY N δ → Real.log (Pr.T u : ℝ) ≤ CT * N.R.m * N.sc.L → 1 ≤ Pr.T u → Reads N eJ δ (Pr.T u) R → LastSide R CT (lastLog W u) := by sorry
