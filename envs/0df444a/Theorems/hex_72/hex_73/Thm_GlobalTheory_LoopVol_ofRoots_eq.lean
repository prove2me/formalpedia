-- Prove2me | Theorems.hex_72.hex_73.Thm_GlobalTheory_LoopVol_ofRoots_eq
-- name    : GlobalTheory.LoopVol.ofRoots_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:47:25.556131+00:00
-- url     : https://prove2.me/theorems/7273f5d2-e033-48de-9735-917863eaec9a
-- title:
--   Loop Vol: of Roots eq
-- statement:
--   The Loop Vol construction uses the of Roots eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingAffine.lean#L28-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingAffine.lean#L28-L46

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

theorem GlobalTheory.LoopVol.ofRoots_eq (R : Finset (Fin N × Fin N)) (hR : ∀ q ∈ R, q.1 < q.2) (c : R → ℂ) (i j : Fin N) :
    ofRoots R c i j = (1 : Matrix (Fin N) (Fin N) ℂ) i j + ∑ q : R, if q.1 = (i, j) then c q else 0 := by sorry
