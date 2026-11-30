-- Prove2me | Theorems.hex_d7.hex_e9.Thm_GlobalTheory_LoopVol_measurePreserving_mul
-- name    : GlobalTheory.LoopVol.measurePreserving_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:40:18.777677+00:00
-- url     : https://prove2.me/theorems/d7e90468-e375-5188-8dd1-1a83e0955c14
-- title:
--   Loop Vol: measure Preserving mul
-- statement:
--   The Loop Vol construction uses the measure Preserving mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingAffine.lean#L70-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingAffine.lean#L70-L93

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_2e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped Classical
open GlobalTheory GlobalTheory.LoopVol
variable {N : ℕ}

theorem GlobalTheory.LoopVol.measurePreserving_mul (R : Finset (Fin N × Fin N)) (hR : ∀ q ∈ R, q.1 < q.2)
    (a b : Matrix (Fin N) (Fin N) ℂ) (ha : IsUpUni a) (hb : IsUpUni b) :
    MeasurePreserving (fun (c : R → ℂ) (q : R) => (a * ofRoots R c * b) q.1.1 q.1.2) volume volume := by sorry
