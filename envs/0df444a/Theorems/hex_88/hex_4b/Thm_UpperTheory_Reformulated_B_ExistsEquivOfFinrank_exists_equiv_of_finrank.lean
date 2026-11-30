-- Prove2me | Theorems.hex_88.hex_4b.Thm_UpperTheory_Reformulated_B_ExistsEquivOfFinrank_exists_equiv_of_finrank
-- name    : UpperTheory.Reformulated.B.ExistsEquivOfFinrank.exists_equiv_of_finrank
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:10.045709+00:00
-- url     : https://prove2.me/theorems/884bd707-d828-5e29-a3b9-3de8c6169d1d
-- title:
--   Exists Equiv Of Finrank: exists equiv of finrank
-- statement:
--   The Exists Equiv Of Finrank construction uses the exists equiv of finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsEquivOfFinrank.lean#L23-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsEquivOfFinrank.lean#L23-L48

import Mathlib
import Definitions.hex_a6.hex_61.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsEquivOfFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.ExistsEquivOfFinrank.exists_equiv_of_finrank :
    ∀ {F : Type} [inst : Field F] [NumberField F]
    {V V' : Type} [inst_2 : AddCommGroup V] [inst_3 : _root_.Module ℚ V] [FiniteDimensional ℚ V]
    [inst_5 : AddCommGroup V'] [inst_6 : _root_.Module ℚ V'] [FiniteDimensional ℚ V']
    (φ : NumberField.RingOfIntegers F →+* Module.End ℚ V) (φ' : NumberField.RingOfIntegers F →+* Module.End ℚ V'),
    Module.finrank ℚ V = Module.finrank ℚ V' →
      ∃ (e : V ≃ₗ[ℚ] V'),
        ∀ (c : NumberField.RingOfIntegers F) (v : V),
          (e : V → V') (((φ : NumberField.RingOfIntegers F → Module.End ℚ V) c : V → V) v) =
            ((φ' : NumberField.RingOfIntegers F → Module.End ℚ V') c : V' → V') ((e : V → V') v) := by sorry
