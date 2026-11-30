-- Prove2me | Theorems.hex_aa.hex_1b.Thm_UpperTheory_Reformulated_B_Yzb1_lidx_finite
-- name    : UpperTheory.Reformulated.B.Yzb1.lidx_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:39:45.109341+00:00
-- url     : https://prove2.me/theorems/aa1b62a7-45c6-570e-96e6-18d03a156a89
-- title:
--   Yzb1: lidx finite
-- statement:
--   The Yzb1 construction uses the lidx finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocLenEqZero.lean#L93-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocLenEqZero.lean#L93-L117

import Mathlib
import Definitions.hex_ec.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocLenEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Yzb1.lidx_finite :
    ∀ {K V : Type} [inst : Field K] [NumberField K] [inst_2 : AddCommGroup V]
      [inst_3 : _root_.Module (NumberField.RingOfIntegers K) V] (A B : Submodule (NumberField.RingOfIntegers K) V)
      (s : NumberField.RingOfIntegers K),
      s ≠ (0 : NumberField.RingOfIntegers K) →
        (∀ x ∈ A, s • x ∈ B) →
          (∀ x ∈ B, s • x ∈ A) →
            {w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) |
                UpperTheory.Reformulated.B.Yzb1.lidx w.asIdeal A B ≠ (0 : ℤ)}.Finite := by sorry
