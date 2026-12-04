-- Prove2me | Theorems.hex_9b.hex_a7.Thm_GlobalTheory_InvTranspose_hasDiv_mul_right
-- name    : GlobalTheory.InvTranspose.hasDiv_mul_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:57:41.252171+00:00
-- url     : https://prove2.me/theorems/9ba72dc9-357c-51de-98b7-8b858c4671be
-- title:
--   Inv Transpose: has Div mul right
-- statement:
--   The Inv Transpose construction uses the has Div mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L134-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L134-L139

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.InvTranspose
variable {L : Type} [Field L] {n : ℕ}
variable [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.InvTranspose.hasDiv_mul_right {O : Subring L} {d : List ℤ} {g k : GL (Fin n) L} (hk : k ∈ GLint (Fin n) O) (h : HasDiv O d g) :
    HasDiv O d (g * k) := by sorry
