-- Prove2me | Theorems.hex_5e.hex_3c.Thm_GlobalTheory_RealIwasawa_proj_mul_eq
-- name    : GlobalTheory.RealIwasawa.proj_mul_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:41:31.272383+00:00
-- url     : https://prove2.me/theorems/5e3cadc7-44c3-4d5b-b761-5415af3e1b5f
-- title:
--   Real Iwasawa: proj mul eq
-- statement:
--   The Real Iwasawa construction uses the proj mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionUnitaryIsotropicFlag.lean#L334-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionUnitaryIsotropicFlag.lean#L334-L339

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

theorem GlobalTheory.RealIwasawa.proj_mul_eq {W W' : Submodule ℂ (Fin n → ℂ)} {P P' : Matrix (Fin n) (Fin n) ℂ} (h1 : ∀ y, P *ᵥ y ∈ W)
    (h2 : ∀ y ∈ W', P' *ᵥ y = y) {g : Matrix (Fin n) (Fin n) ℂ} (hg : ∀ y ∈ W, g *ᵥ y ∈ W') :
    P' * g * P = g * P := by sorry
