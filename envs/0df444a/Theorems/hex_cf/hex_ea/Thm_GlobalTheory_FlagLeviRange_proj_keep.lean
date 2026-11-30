-- Prove2me | Theorems.hex_cf.hex_ea.Thm_GlobalTheory_FlagLeviRange_proj_keep
-- name    : GlobalTheory.FlagLeviRange.proj_keep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:16:25.231922+00:00
-- url     : https://prove2.me/theorems/cfeaebd8-514e-571a-9868-9f122647a0d2
-- title:
--   Flag Levi Range: proj keep
-- statement:
--   The Flag Levi Range construction uses the proj keep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemMaxCompactInterLeviIffFrame.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemMaxCompactInterLeviIffFrame.lean#L30-L41

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_40.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaxCompactInterLeviIffFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagLeviRange
variable {n a : ℕ} {j : Fin a → ℕ}

theorem GlobalTheory.FlagLeviRange.proj_keep (T : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ) (h1 : ∀ i, (T i)ᴴ * T i = 1)
    (h2 : ∀ i k, i ≠ k → (T i)ᴴ * T k = 0) (l : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (c : ∀ i, Matrix (Fin (j i)) (Fin (j i)) ℂ) (hA : ∀ i, A * T i = T i * c i) :
    proj T l * (A * proj T l) = A * proj T l := by sorry
