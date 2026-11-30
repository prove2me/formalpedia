-- Prove2me | Theorems.hex_9d.hex_96.Thm_GlobalTheory_RadCov_lowers_mul_zero
-- name    : GlobalTheory.RadCov.lowers_mul_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:26:42.228274+00:00
-- url     : https://prove2.me/theorems/9d964481-4b38-549e-9238-df052afb6c7a
-- title:
--   Rad Cov: lowers mul zero
-- statement:
--   The Rad Cov construction uses the lowers mul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowersMulZero.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowersMulZero.lean#L56-L63

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RadCov
variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {n : ℕ}

theorem GlobalTheory.RadCov.lowers_mul_zero {F : ℕ → Submodule R (Fin n → K)} {c : ℕ} {X Y : Matrix (Fin n) (Fin n) K}
    (hX : X ∈ lowers F c) (hY : Y ∈ lowers F 0) :
    X * Y ∈ lowers F (c + 1) ∧ Y * X ∈ lowers F (c + 1) := by sorry
