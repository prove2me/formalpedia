-- Prove2me | Theorems.hex_a5.hex_da.Thm_UpperTheory_Reformulated_B_Yzb2_lidx_finite
-- name    : UpperTheory.Reformulated.B.Yzb2.lidx_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:39:44.937852+00:00
-- url     : https://prove2.me/theorems/a5daf376-4004-58c8-80a0-8166f57e7d48
-- title:
--   Yzb2: lidx finite
-- statement:
--   The Yzb2 construction uses the lidx finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LidxFinite.lean#L108-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LidxFinite.lean#L108-L138

import Mathlib
import Definitions.hex_b0.hex_b6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LidxFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Yzb2.lidx_finite :
    ∀ {K V : Type} [inst : Field K] [NumberField K] [inst_2 : AddCommGroup V]
      [inst_3 : _root_.Module (NumberField.RingOfIntegers K) V] (A B : Submodule (NumberField.RingOfIntegers K) V),
      A.FG →
        B.FG →
          (∀ x ∈ A, ∃ (s : NumberField.RingOfIntegers K), s ≠ (0 : NumberField.RingOfIntegers K) ∧ s • x ∈ B) →
            (∀ x ∈ B, ∃ (s : NumberField.RingOfIntegers K), s ≠ (0 : NumberField.RingOfIntegers K) ∧ s • x ∈ A) →
              {w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) |
                  UpperTheory.Reformulated.B.Yzb2.lidx w.asIdeal A B ≠ (0 : ℤ)}.Finite := by sorry
