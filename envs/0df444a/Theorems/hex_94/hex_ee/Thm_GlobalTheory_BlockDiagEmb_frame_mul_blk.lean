-- Prove2me | Theorems.hex_94.hex_ee.Thm_GlobalTheory_BlockDiagEmb_frame_mul_blk
-- name    : GlobalTheory.BlockDiagEmb.frame_mul_blk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:18:45.990135+00:00
-- url     : https://prove2.me/theorems/94ee6664-a484-500c-965b-c2c14bd9c552
-- title:
--   Block Diag Emb: frame mul blk
-- statement:
--   The Block Diag Emb construction uses the frame mul blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBlockDiagUnitaryProductHom.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBlockDiagUnitaryProductHom.lean#L18-L26

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_e2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBlockDiagUnitaryProductHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.BlockDiagEmb
variable {n : ℕ} {σ ι : Type} [Fintype σ] {π : σ → ι} {m : ι → ℕ}
variable {T : ∀ s, Matrix (Fin n) (Fin (m (π s))) ℂ}

theorem GlobalTheory.BlockDiagEmb.frame_mul_blk (h1 : ∀ s, (T s)ᴴ * T s = 1) (h0 : ∀ s t, s ≠ t → (T s)ᴴ * T t = 0)
    (k : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ) (s : σ) :
    (T s)ᴴ * blk T k = k (π s) * (T s)ᴴ := by sorry
