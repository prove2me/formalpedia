-- Prove2me | Theorems.hex_60.hex_02.Thm_GlobalTheory_HaarMul_measurePreserving_mul_mul
-- name    : GlobalTheory.HaarMul.measurePreserving_mul_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:42:22.774717+00:00
-- url     : https://prove2.me/theorems/600214b3-72dd-5c4b-9960-ec2a1e9b0365
-- title:
--   Haar Mul: measure Preserving mul mul
-- statement:
--   The Haar Mul construction uses the measure Preserving mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingWithDensity.lean#L28-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingWithDensity.lean#L28-L81

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentSkew
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingWithDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open GlobalTheory GlobalTheory.HaarMul

theorem GlobalTheory.HaarMul.measurePreserving_mul_mul : ∀ (j : ℕ) (a b : Matrix (Fin j) (Fin j) ℂ), a.det ≠ 0 → b.det ≠ 0 →
    MeasurePreserving (fun (x : Fin j → Fin j → ℂ) (r s : Fin j) => (a * Matrix.of x * b) r s)
      (haarLoc j) (haarLoc j) := by sorry
