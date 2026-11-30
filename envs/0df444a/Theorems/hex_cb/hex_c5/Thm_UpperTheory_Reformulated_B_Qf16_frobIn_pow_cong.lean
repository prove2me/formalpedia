-- Prove2me | Theorems.hex_cb.hex_c5.Thm_UpperTheory_Reformulated_B_Qf16_frobIn_pow_cong
-- name    : UpperTheory.Reformulated.B.Qf16.frobIn_pow_cong
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:25.783062+00:00
-- url     : https://prove2.me/theorems/cbc52b0b-ae45-42b9-9155-0cc816dadbba
-- title:
--   Qf16: frob In pow cong
-- statement:
--   The Qf16 construction uses the frob In pow cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FrobInPowCong.lean#L3-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FrobInPowCong.lean#L3-L20

import Mathlib
import Definitions.hex_44.hex_c1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FrobInPowCong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qf16.frobIn_pow_cong :
    ∀ {Ω : Type} [inst : Field Ω] (A : ValuationSubring Ω)
    {a b : Ω},
    (A.valuation : Ω → A.ValueGroup) a ≤ (1 : A.ValueGroup) →
      (A.valuation : Ω → A.ValueGroup) b ≤ (1 : A.ValueGroup) →
        (A.valuation : Ω → A.ValueGroup) (a - b) < (1 : A.ValueGroup) →
          ∀ (m : ℕ), (A.valuation : Ω → A.ValueGroup) (a ^ m - b ^ m) < (1 : A.ValueGroup) := by sorry
