-- Prove2me | Theorems.hex_50.hex_a9.Thm_GlobalTheory_T_frobeniusKernelIdeal_eq_kernel_relativeFrobenius
-- name    : GlobalTheory.T.frobeniusKernelIdeal_eq_kernel_relativeFrobenius
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:35:44.232643+00:00
-- url     : https://prove2.me/theorems/50a9ab6c-0be6-5692-8df6-222e804c9d0d
-- title:
--   T: frobenius Kernel Ideal eq kernel relative Frobenius
-- statement:
--   The T construction uses the frobenius Kernel Ideal eq kernel relative Frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusKernelIdealEqKernelRelativeFrobeniusStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusKernelIdealEqKernelRelativeFrobeniusStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusKernelIdealEqKernelRelativeFrobenius
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_dc.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusKernelIdealEqKernelRelativeFrobeniusStatement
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

theorem GlobalTheory.T.frobeniusKernelIdeal_eq_kernel_relativeFrobenius : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (h : (p : R) = 0) (G : PDivGroup p R) (n : ℕ), frobKerIdeal p R (G.A n) = kerIdeal ((relFrob h G).app n) := by sorry
