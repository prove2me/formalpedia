-- Prove2me | Theorems.hex_50.hex_00.Thm_GlobalTheory_CartanRefl_exists_comm
-- name    : GlobalTheory.CartanRefl.exists_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:40:32.887271+00:00
-- url     : https://prove2.me/theorems/5000bb6c-bf4e-5918-acea-1eb4bbcb91d6
-- title:
--   Cartan Refl: exists comm
-- statement:
--   The Cartan Refl construction uses the exists comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionCommQuasiReflection.lean#L83-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionCommQuasiReflection.lean#L83-L133

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_bc.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionCommQuasiReflection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.IndefR.Datum
open scoped ComplexOrder MatrixOrder
open GlobalTheory GlobalTheory.CartanRefl

theorem GlobalTheory.CartanRefl.exists_comm {k : ℕ} {G r : Matrix (Fin k) (Fin k) ℂ} (hG : Gᴴ = G) (hd : G.det ≠ 0)
    (hr : r * r = 1) (hrG : rᴴ * G * r = G) : ∃ s, IsCartanInv G s ∧ s * r = r * s := by sorry
