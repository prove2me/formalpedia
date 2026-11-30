-- Prove2me | Theorems.hex_7f.hex_37.Thm_GlobalTheory_BlockDiagEmb_blk_hs
-- name    : GlobalTheory.BlockDiagEmb.blk_hs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:31:18.951305+00:00
-- url     : https://prove2.me/theorems/7f37f4f1-c2d5-5503-88f2-db8acff412ce
-- title:
--   Block Diag Emb: blk hs
-- statement:
--   The Block Diag Emb construction uses the blk hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBlockDiagUnitaryProductHom.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBlockDiagUnitaryProductHom.lean#L64-L68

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

theorem GlobalTheory.BlockDiagEmb.blk_hs (h1 : ∀ s, (T s)ᴴ * T s = 1) (h0 : ∀ s t, s ≠ t → (T s)ᴴ * T t = 0)
    (k : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ) :
    Formalism.REAL.hs (blk T k) = ∑ s, Formalism.REAL.hs (k (π s)) := by sorry
