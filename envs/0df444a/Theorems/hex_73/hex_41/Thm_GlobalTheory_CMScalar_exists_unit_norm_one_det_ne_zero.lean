-- Prove2me | Theorems.hex_73.hex_41.Thm_GlobalTheory_CMScalar_exists_unit_norm_one_det_ne_zero
-- name    : GlobalTheory.CMScalar.exists_unit_norm_one_det_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:46:14.142002+00:00
-- url     : https://prove2.me/theorems/7341b464-27ce-4ff9-b690-afa7c2132707
-- title:
--   CMScalar: exists unit norm one det ne zero
-- statement:
--   The CMScalar construction uses the exists unit norm one det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormOneCmFieldDetOneAddNeZeroCharZero.lean#L14-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormOneCmFieldDetOneAddNeZeroCharZero.lean#L14-L77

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

theorem GlobalTheory.CMScalar.exists_unit_norm_one_det_ne_zero (L : Type) [Field L] [NumberField L] [IsCMField L] (K : Type) [Field K]
    [CharZero K] (n : ℕ) (M : (L →+* K) → Matrix (Fin n) (Fin n) K) :
    ∃ u : L, u * (IsCMField.complexConj L : L →+* L) u = 1 ∧ ∀ σ : L →+* K, (1 + σ u • M σ).det ≠ 0 := by sorry
