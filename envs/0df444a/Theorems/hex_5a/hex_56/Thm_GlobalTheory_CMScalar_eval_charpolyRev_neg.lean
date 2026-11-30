-- Prove2me | Theorems.hex_5a.hex_56.Thm_GlobalTheory_CMScalar_eval_charpolyRev_neg
-- name    : GlobalTheory.CMScalar.eval_charpolyRev_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:46:01.094664+00:00
-- url     : https://prove2.me/theorems/5a5663e0-cbc7-5d4c-b8fc-9c062cf991f7
-- title:
--   CMScalar: eval charpoly Rev neg
-- statement:
--   The CMScalar construction uses the eval charpoly Rev neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormOneCmFieldDetOneAddNeZeroCharZero.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormOneCmFieldDetOneAddNeZeroCharZero.lean#L7-L12

import Mathlib
import Definitions.hex_75.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormOneCmFieldDetOneAddNeZeroCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CMScalar
open Matrix Polynomial

theorem GlobalTheory.CMScalar.eval_charpolyRev_neg {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (w : K) :
    (-A).charpolyRev.eval w = (1 + w • A).det := by sorry
