-- Prove2me | Theorems.hex_50.hex_fa.Thm_UpperTheory_Reformulated_B_ComplexCommonEigenvectorOfFinrankEq_common_eig
-- name    : UpperTheory.Reformulated.B.ComplexCommonEigenvectorOfFinrankEq.common_eig
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T16:45:44.47476+00:00
-- url     : https://prove2.me/theorems/50fadbf8-1b01-59df-9c17-463e12b8ce23
-- title:
--   Complex Common Eigenvector Of Finrank Eq: common eig
-- statement:
--   The Complex Common Eigenvector Of Finrank Eq construction uses the common eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CommonEigenvalueSecond.lean#L4-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CommonEigenvalueSecond.lean#L4-L39

import Mathlib
import Definitions.hex_a7.hex_ee.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvalue
import Definitions.hex_97.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvalueSecond
import Theorems.hex_6e.hex_c6.Thm_UpperTheory_Reformulated_B_CommonEigenvectorOfCommutingSet_common_eig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.ComplexCommonEigenvectorOfFinrankEq.common_eig :
    ∀ {ι M : Type} [inst : AddCommGroup M]
    [inst_1 : _root_.Module ℂ M] [FiniteDimensional ℂ M] (f : ι → Module.End ℂ M),
    (∀ (i j : ι), Commute (f i) (f j)) →
      ∀ (n : ℕ) (W : Submodule ℂ M),
        Module.finrank ℂ ↥W = n →
          W ≠ ⊥ →
            (∀ (i : ι), ∀ x ∈ W, (f i : M → M) x ∈ W) →
              ∃ v ∈ W, v ≠ (0 : M) ∧ ∀ (i : ι), ∃ (c : ℂ), (f i : M → M) v = c • v := by sorry
