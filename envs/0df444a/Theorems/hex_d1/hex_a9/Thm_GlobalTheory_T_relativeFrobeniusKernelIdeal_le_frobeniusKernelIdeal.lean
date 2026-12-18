-- Prove2me | Theorems.hex_d1.hex_a9.Thm_GlobalTheory_T_relativeFrobeniusKernelIdeal_le_frobeniusKernelIdeal
-- name    : GlobalTheory.T.relativeFrobeniusKernelIdeal_le_frobeniusKernelIdeal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:24:06.478758+00:00
-- url     : https://prove2.me/theorems/d1a93add-ace1-52ca-9476-d111c02fc5ad
-- title:
--   T: relative Frobenius Kernel Ideal le frobenius Kernel Ideal
-- statement:
--   The T construction uses the relative Frobenius Kernel Ideal le frobenius Kernel Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeFrobeniusKernelIdealLeFrobeniusKernelIdeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeFrobeniusKernelIdealLeFrobeniusKernelIdeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFrobeniusKernelIdealLeFrobeniusKernelIde
import Mathlib
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFrobeniusKernelIdealLeFrobeniusKernelIdeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relativeFrobeniusKernelIdeal_le_frobeniusKernelIdeal : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (h : (p : R) = 0) (G : PDivGroup p R) (n : ℕ), kerIdeal ((relFrob h G).app n) ≤ frobKerIdeal p R (G.A n) := by sorry
