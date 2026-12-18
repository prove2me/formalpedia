-- Prove2me | Theorems.hex_9e.hex_56.Thm_GlobalTheory_PDivGroup_app_one_eq_zero_of_mem_kerIdeal_of_comp_eq_prime_smul
-- name    : GlobalTheory.PDivGroup.app_one_eq_zero_of_mem_kerIdeal_of_comp_eq_prime_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:15:14.260646+00:00
-- url     : https://prove2.me/theorems/9e5616c3-0eae-5f67-8238-8c8c21d05607
-- title:
--   PDiv Group: app one eq zero of mem ker Ideal of comp eq prime smul
-- statement:
--   The PDiv Group construction uses the app one eq zero of mem ker Ideal of comp eq prime smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppOneEqZeroOfKernelIdealOfCompEqPrimeSmul.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppOneEqZeroOfKernelIdealOfCompEqPrimeSmul.lean#L11-L26

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_80.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppOneEqZeroOfKernelIdealOfCompEqPrimeSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
open GlobalTheory GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.app_one_eq_zero_of_mem_kerIdeal_of_comp_eq_prime_smul :
    ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (G H : PDivGroup p R) (f : G ⟶ H) (g : H ⟶ G),
      g ≫ f = (p : ℤ_[p]) • 𝟙 H → ∀ a ∈ kerIdeal (f.app 1), g.app 1 a = 0 := by sorry
