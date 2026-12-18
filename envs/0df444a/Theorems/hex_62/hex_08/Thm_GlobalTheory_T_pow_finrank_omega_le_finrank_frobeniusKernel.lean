-- Prove2me | Theorems.hex_62.hex_08.Thm_GlobalTheory_T_pow_finrank_omega_le_finrank_frobeniusKernel
-- name    : GlobalTheory.T.pow_finrank_omega_le_finrank_frobeniusKernel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:19:57.283736+00:00
-- url     : https://prove2.me/theorems/6208aa11-e89f-555a-9f6b-bd14fab6f23a
-- title:
--   T: pow finrank omega le finrank frobenius Kernel
-- statement:
--   The T construction uses the pow finrank omega le finrank frobenius Kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowFinrankOmegaLeFinrankFrobeniusKernelStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowFinrankOmegaLeFinrankFrobeniusKernelStatement.lean#L9-L10

import Mathlib
import Definitions.hex_9a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankOmegaLeFinrankFrobeniusKernel
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_68.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankOmegaLeFinrankFrobeniusKernelStatement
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

theorem GlobalTheory.T.pow_finrank_omega_le_finrank_frobeniusKernel : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (h : (p : K) = 0) (G : PDivGroup p K), ∀ r : ℕ, (p ^ r) ^ Module.finrank K G.omega ≤ Module.finrank K (G.A r ⧸ frobKerIdeal (p ^ r) K (G.A r)) := by sorry
