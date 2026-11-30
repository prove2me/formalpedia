-- Prove2me | Theorems.hex_69.hex_bf.Thm_GlobalTheory_GenericForm_polyEquiv_one_tmul
-- name    : GlobalTheory.GenericForm.polyEquiv_one_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:35:38.963893+00:00
-- url     : https://prove2.me/theorems/69bf871c-f176-4241-a462-c93f0b78e2d4
-- title:
--   Generic Form: poly Equiv one tmul
-- statement:
--   The Generic Form construction uses the poly Equiv one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericLinearFormPrime.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericLinearFormPrime.lean#L21-L22

import Mathlib
import Definitions.hex_c6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsWeaklyRegularMapCAppendMapLinForm
import Definitions.hex_92.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericLinearFormPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GenericForm
variable (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] (N : ℕ)

theorem GlobalTheory.GenericForm.polyEquiv_one_tmul (x : A) : polyEquiv k A N (1 ⊗ₜ x) = C x := by sorry
