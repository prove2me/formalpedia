-- Prove2me | Theorems.hex_49.hex_f6.Thm_UpperTheory_KR_sum_log_bad_le
-- name    : UpperTheory.KR.sum_log_bad_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:27:06.590534+00:00
-- url     : https://prove2.me/theorems/49f62b2b-9d59-5d61-a730-3248210e5df0
-- title:
--   KR: sum log bad le
-- statement:
--   The KR construction uses the sum log bad le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/BadLog.lean#L10-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/BadLog.lean#L10-L40

import Mathlib
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
import Definitions.hex_03.hex_ee.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_RadBounds2
import Definitions.hex_d0.hex_51.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_RamEq
import Definitions.hex_4b.hex_39.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LogRdSum
import Definitions.hex_8f.hex_28.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_BadLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open NumberField Formalism.HC

theorem UpperTheory.KR.sum_log_bad_le :
    ∀ {φ : Frame} (H : HostAx φ) (M : ℕ) (S : Finset ℕ), M ≠ 0 →
      (∀ p ∈ S, p.Prime ∧ (p = 2 ∨ p = H.d ∨ p ∣ (discr H.E).natAbs ∨ p ∣ M)) →
        ∑ p ∈ S, Real.log p ≤ 2 * Real.log H.rd + Real.log M := by sorry
