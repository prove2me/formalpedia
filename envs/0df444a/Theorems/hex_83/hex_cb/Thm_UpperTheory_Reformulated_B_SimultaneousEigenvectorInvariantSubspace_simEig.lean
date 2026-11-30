-- Prove2me | Theorems.hex_83.hex_cb.Thm_UpperTheory_Reformulated_B_SimultaneousEigenvectorInvariantSubspace_simEig
-- name    : UpperTheory.Reformulated.B.SimultaneousEigenvectorInvariantSubspace.simEig
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:10:40.53205+00:00
-- url     : https://prove2.me/theorems/83cb7845-8ebc-47d1-b42d-4db48a29ac2b
-- title:
--   Simultaneous Eigenvector Invariant Subspace: sim Eig
-- statement:
--   The Simultaneous Eigenvector Invariant Subspace construction uses the sim Eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SimultaneousEigenvectors.lean#L4-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SimultaneousEigenvectors.lean#L4-L50

import Mathlib
import Definitions.hex_a7.hex_ee.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvalue
import Definitions.hex_bb.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SimultaneousEigenvectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.SimultaneousEigenvectorInvariantSubspace.simEig :
    ∀ {K M : Type} [inst : Field K] [IsAlgClosed K] [inst_2 : AddCommGroup M]
    [inst_3 : _root_.Module K M] [FiniteDimensional K M] {J : Type} (T : J → Module.End K M),
    (∀ (i j : J), T i * T j = T j * T i) →
      ∀ (d : ℕ) (U : Submodule K M),
        Module.finrank K ↥U = d →
          U ≠ ⊥ →
            (∀ (j : J), ∀ x ∈ U, (T j : M → M) x ∈ U) →
              ∃ v ∈ U, v ≠ (0 : M) ∧ ∀ (j : J), ∃ (c : K), (T j : M → M) v = c • v := by sorry
