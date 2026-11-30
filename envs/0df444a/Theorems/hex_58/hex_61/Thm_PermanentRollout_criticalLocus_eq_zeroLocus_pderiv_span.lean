-- Prove2me | Theorems.hex_58.hex_61.Thm_PermanentRollout_criticalLocus_eq_zeroLocus_pderiv_span
-- name    : PermanentRollout.criticalLocus_eq_zeroLocus_pderiv_span
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:33.785013+00:00
-- url     : https://prove2.me/theorems/58617c6d-26b0-4cef-b015-0052c7f47a76
-- title:
--   PermanentRollout.criticalLocus_eq_zeroLocus_pderiv_span
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.criticalLocus_eq_zeroLocus_pderiv_span {ι : Type} (P : MvPolynomial ι ℂ) :
    criticalLocus P =
      MvPolynomial.zeroLocus ℂ
        (Ideal.span (Set.range fun i : ι => MvPolynomial.pderiv i P)) := by sorry
