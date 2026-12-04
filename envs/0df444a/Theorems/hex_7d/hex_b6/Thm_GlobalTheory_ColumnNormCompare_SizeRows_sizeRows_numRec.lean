-- Prove2me | Theorems.hex_7d.hex_b6.Thm_GlobalTheory_ColumnNormCompare_SizeRows_sizeRows_numRec
-- name    : GlobalTheory.ColumnNormCompare.SizeRows.sizeRows_numRec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:17:08.737201+00:00
-- url     : https://prove2.me/theorems/7db65730-3a47-5d70-938e-9b302fbdec76
-- title:
--   Size Rows: size Rows num Rec
-- statement:
--   The Size Rows construction uses the size Rows num Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLeLOfLeCond.lean#L75-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLeLOfLeCond.lean#L75-L143

import Mathlib
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLeLOfLeCond
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.ColumnNormCompare
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recWts recSeam recGlob Twist)
open GlobalTheory GlobalTheory.ColumnNormCompare GlobalTheory.ColumnNormCompare.SizeRows
variable {D : D7} {large₂ : SizeData₂ D}

theorem GlobalTheory.ColumnNormCompare.SizeRows.sizeRows_numRec : ∀ (D : D7) (large₂ : SizeData₂ D) (EX : ErrX D), ConjugateFieldBounds.ParamHyp large₂ EX 25 → PageRows large₂ EX → ∀ (u : D.what₂.Word), (∀ j ∈ (numDatumOfParameters D large₂).lifts, ∀ z, ∀ i < D.R.N (j - 1), 0 ≤ (numDatumOfParameters D large₂).nu (codeRec large₂ u) j z i ∧ (((numDatumOfParameters D large₂).nu (codeRec large₂ u) j z i : ℚ) : ℝ) ≤ 3 * large₂.sc.a) → PlaceLogThetaBounds.SizeRows (numDatumOfParameters D large₂) (codeRec large₂ u) (D.mem u).A.T := by sorry
