-- Prove2me | Theorems.hex_5d.hex_4a.Thm_GlobalTheory_HoweR_qop_quadratic_on_eigenvector
-- name    : GlobalTheory.HoweR.qop_quadratic_on_eigenvector
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:53:48.022486+00:00
-- url     : https://prove2.me/theorems/5d4ab889-f8c8-57c3-959e-a0495adcacc0
-- title:
--   Howe R: qop quadratic on eigenvector
-- statement:
--   The Howe R construction uses the qop quadratic on eigenvector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticOperatorEigenvectorDiagonalBlockIdentit.lean#L7-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticOperatorEigenvectorDiagonalBlockIdentit.lean#L7-L31

import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_41.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticOperatorEigenvectorDiagonalBlockIdentit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR

theorem GlobalTheory.HoweR.qop_quadratic_on_eigenvector : ∀ (ι M : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] (s : ι → Bool) (F : ι → ι → Module.End ℂ M), ∀ (α β x : ℂ) (y : ι → M), (∀ a b, qop F α β a b = 0) → (∀ a, s a = false → y a = 0) → (∀ a, s a = true → ∑ b, F a b (y b) = x • y a) → (∀ j, s j = false → ∑ b, F j b (y b) = 0) → ∀ a, (x ^ 2 - α * x - β) • y a = 0 := by sorry
