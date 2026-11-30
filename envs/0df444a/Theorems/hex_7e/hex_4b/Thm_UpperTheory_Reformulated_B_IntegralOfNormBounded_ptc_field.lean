-- Prove2me | Theorems.hex_7e.hex_4b.Thm_UpperTheory_Reformulated_B_IntegralOfNormBounded_ptc_field
-- name    : UpperTheory.Reformulated.B.IntegralOfNormBounded.ptc_field
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:20.868076+00:00
-- url     : https://prove2.me/theorems/7e4b6a29-1c39-5529-ae6d-4d34b526e6a6
-- title:
--   Integral Of Norm Bounded: ptc field
-- statement:
--   The Integral Of Norm Bounded construction uses the ptc field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntegralOfNormBounded.lean#L58-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntegralOfNormBounded.lean#L58-L123

import Mathlib
import Definitions.hex_d7.hex_fd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralOfNormBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.IntegralOfNormBounded.ptc_field :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] {R : Type}
    [inst_1 : CommRing R] [inst_2 : IsLocalRing R] [inst_3 : Algebra ℤ_[l] R] {K : Type} [inst_4 : Field K]
    [inst_5 : Algebra ℚ_[l] K] [Module.Finite ℚ_[l] K] [inst_7 : Algebra ℤ_[l] K] [IsScalarTower ℤ_[l] ℚ_[l] K]
    (x : R →ₐ[ℤ_[l]] K),
    ∀ a ∈ IsLocalRing.maximalIdeal R,
      IsIntegral ℤ_[l] ((x : R → K) a) ∧ ∃ (n : ℕ) (b : K), IsIntegral ℤ_[l] b ∧ (x : R → K) a ^ n = (↑l : K) * b := by sorry
