-- Prove2me | Theorems.hex_ae.hex_de.Thm_GlobalTheory_ChowIncl_incl_mul_transpose
-- name    : GlobalTheory.ChowIncl.incl_mul_transpose
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:43:02.781179+00:00
-- url     : https://prove2.me/theorems/aede5d56-0f3b-5d26-9f5d-f853e5e918d1
-- title:
--   Chow Incl: incl mul transpose
-- statement:
--   The Chow Incl construction uses the incl mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormCoordinateSubstitution.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormCoordinateSubstitution.lean#L85-L93

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_49.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormCoordinateSubstitution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChowIncl
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt
variable {K : Type} [Field K] {N n : ℕ}

theorem GlobalTheory.ChowIncl.incl_mul_transpose (h : N ≤ n) :
    (Matrix.of fun (j : Fin N) (k : Fin n) => if (j : ℕ) = (k : ℕ) then (1 : K) else 0) *
      (Matrix.of fun (j : Fin N) (k : Fin n) => if (j : ℕ) = (k : ℕ) then (1 : K) else 0).transpose = 1 := by sorry
