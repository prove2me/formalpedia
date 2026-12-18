-- Prove2me | Theorems.hex_c2.hex_fa.Thm_GlobalTheory_T_finrank_frobeniusKernelQuotient_le_pow_cotangent
-- name    : GlobalTheory.T.finrank_frobeniusKernelQuotient_le_pow_cotangent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:20:03.563865+00:00
-- url     : https://prove2.me/theorems/c2fa0f49-7c1d-5287-8a35-05c3bac5a3ff
-- title:
--   T: finrank frobenius Kernel Quotient le pow cotangent
-- statement:
--   The T construction uses the finrank frobenius Kernel Quotient le pow cotangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFrobeniusKernelQuotientLePowCotangentStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFrobeniusKernelQuotientLePowCotangentStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFrobeniusKernelQuotientLePowCotangent
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_19.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFrobeniusKernelQuotientLePowCotangentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_frobeniusKernelQuotient_le_pow_cotangent : ∀ (q : ℕ) (K H : Type) [Field K] [CommRing H] [Bialgebra K H] [Module.Finite K H], 0 < q → Module.finrank K (H ⧸ frobKerIdeal q K H) ≤ q ^ Module.finrank K (Cot K H) := by sorry
