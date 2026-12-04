-- Prove2me | Theorems.hex_a6.hex_d7.Thm_GlobalTheory_FockLowDeg_isKC_Eab_diag
-- name    : GlobalTheory.FockLowDeg.isKC_Eab_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:03:45.778879+00:00
-- url     : https://prove2.me/theorems/a6d7d4c9-7dff-5ba4-9369-7b48a8c14e4d
-- title:
--   Fock Low Deg: is KC Eab diag
-- statement:
--   The Fock Low Deg construction uses the is KC Eab diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterComponentDegreeLowerBound.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterComponentDegreeLowerBound.lean#L11-L17

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FockLowDeg
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.FockLowDeg.isKC_Eab_diag {P Q : ℕ} (a : Ix P Q) : IsKC (Eab a a : Mat P Q) := by sorry
