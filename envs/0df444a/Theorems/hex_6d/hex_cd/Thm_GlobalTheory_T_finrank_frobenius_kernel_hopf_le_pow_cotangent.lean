-- Prove2me | Theorems.hex_6d.hex_cd.Thm_GlobalTheory_T_finrank_frobenius_kernel_hopf_le_pow_cotangent
-- name    : GlobalTheory.T.finrank_frobenius_kernel_hopf_le_pow_cotangent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:47:51.375253+00:00
-- url     : https://prove2.me/theorems/6dcd06d0-5acd-5959-be21-7a9210e36e62
-- title:
--   T: finrank frobenius kernel hopf le pow cotangent
-- statement:
--   The T construction uses the finrank frobenius kernel hopf le pow cotangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFrobeniusKernelHopfLePowCotangentStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFrobeniusKernelHopfLePowCotangentStatement.lean#L9-L10

import Mathlib
import Definitions.hex_69.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFrobeniusKernelHopfLePowCotangent
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFrobeniusKernelHopfLePowCotangentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_frobenius_kernel_hopf_le_pow_cotangent : ∀ (p : ℕ) [Fact p.Prime] (K H : Type) [Field K] [CharP K p] [CommRing H] [HopfAlgebra K H] [Module.Finite K H], Module.finrank K (H ⧸ frobKerIdeal p K H) ≤ p ^ Module.finrank K (Cot K H) := by sorry
