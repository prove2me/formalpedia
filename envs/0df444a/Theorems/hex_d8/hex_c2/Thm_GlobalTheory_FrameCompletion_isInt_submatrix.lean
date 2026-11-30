-- Prove2me | Theorems.hex_d8.hex_c2.Thm_GlobalTheory_FrameCompletion_isInt_submatrix
-- name    : GlobalTheory.FrameCompletion.isInt_submatrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T17:05:07.964914+00:00
-- url     : https://prove2.me/theorems/d8c21875-e672-42ed-8c48-334d6ff80502
-- title:
--   Frame Completion: is Int submatrix
-- statement:
--   The Frame Completion construction uses the is Int submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubledLatticePrimitiveIsotropicFrameCompletion.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubledLatticePrimitiveIsotropicFrameCompletion.lean#L115-L116

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_1b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubledLatticePrimitiveIsotropicFrameCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.InertZeta GlobalTheory.SatakeWeyl
open GlobalTheory GlobalTheory.FrameCompletion
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L}

theorem GlobalTheory.FrameCompletion.isInt_submatrix {ι κ ι' κ' : Type} {M : Matrix ι κ L} (hM : IsInt M) (f : ι' → ι) (g : κ' → κ) :
    IsInt (M.submatrix f g) := by sorry
