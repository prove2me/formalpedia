-- Prove2me | Theorems.hex_a7.hex_4b.Thm_GlobalTheory_T_app_one_eq_zero_of_kernel_ideal_of_comp_eq_prime_smul
-- name    : GlobalTheory.T.app_one_eq_zero_of_kernel_ideal_of_comp_eq_prime_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:29:37.653299+00:00
-- url     : https://prove2.me/theorems/a74be1f5-e82e-5379-a03e-c855ba2bdde3
-- title:
--   T: app one eq zero of kernel ideal of comp eq prime smul
-- statement:
--   The T construction uses the app one eq zero of kernel ideal of comp eq prime smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppOneEqZeroOfKernelIdealOfCompEqPrimeSmulStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppOneEqZeroOfKernelIdealOfCompEqPrimeSmulStatement.lean#L9-L10

import Mathlib
import Definitions.hex_80.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppOneEqZeroOfKernelIdealOfCompEqPrimeSmul
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_9c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppOneEqZeroOfKernelIdealOfCompEqPrimeSmulStatement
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

theorem GlobalTheory.T.app_one_eq_zero_of_kernel_ideal_of_comp_eq_prime_smul : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (G H : PDivGroup p R) (f : G ⟶ H) (g : H ⟶ G), g ≫ f = (p : ℤ_[p]) • 𝟙 H → ∀ a ∈ kerIdeal (f.app 1), g.app 1 a = 0 := by sorry
