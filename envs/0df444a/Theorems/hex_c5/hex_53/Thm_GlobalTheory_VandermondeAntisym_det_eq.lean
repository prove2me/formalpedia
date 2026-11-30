-- Prove2me | Theorems.hex_c5.hex_53.Thm_GlobalTheory_VandermondeAntisym_det_eq
-- name    : GlobalTheory.VandermondeAntisym.det_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:04:31.880037+00:00
-- url     : https://prove2.me/theorems/c553e38c-2f4f-4dbf-bcdc-93d36694ac39
-- title:
--   Vandermonde Antisym: det eq
-- statement:
--   The Vandermonde Antisym construction uses the det eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdIoiSubEqAntisymmMonomial.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdIoiSubEqAntisymmMonomial.lean#L15-L26

import Mathlib
import Definitions.hex_50.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdIoiSubEqAntisymmMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.VandermondeAntisym

theorem GlobalTheory.VandermondeAntisym.det_eq (n : ℕ) :
    (Matrix.of fun i j : Fin n => (-X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - (j : ℕ))).det =
      ∏ i : Fin n, ∏ i' ∈ Finset.Ioi i, ((X i' : MvPolynomial (Fin n) ℝ) - X i) := by sorry
