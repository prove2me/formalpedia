-- Prove2me | Theorems.hex_d8.hex_2e.Thm_GlobalTheory_RealIwasawa_dot_eq_zero_of_proj
-- name    : GlobalTheory.RealIwasawa.dot_eq_zero_of_proj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:31:37.847294+00:00
-- url     : https://prove2.me/theorems/d82eb0a8-6a31-57af-9b11-0496f4fa0830
-- title:
--   Real Iwasawa: dot eq zero of proj
-- statement:
--   The Real Iwasawa construction uses the dot eq zero of proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionUnitaryIsotropicFlag.lean#L356-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionUnitaryIsotropicFlag.lean#L356-L358

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {n : ℕ}

theorem GlobalTheory.RealIwasawa.dot_eq_zero_of_proj {W : Submodule ℂ (Fin n → ℂ)} {P : Matrix (Fin n) (Fin n) ℂ} (h0 : Pᴴ = P)
    (h2 : ∀ y ∈ W, P *ᵥ y = y) {z : Fin n → ℂ} (hz : P *ᵥ z = 0) : ∀ x ∈ W, star x ⬝ᵥ z = 0 := by sorry
