-- Prove2me | Theorems.hex_5e.hex_1a.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_le_div_add_one_or_add_le
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.le_div_add_one_or_add_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:33:09.308088+00:00
-- url     : https://prove2.me/theorems/5e1a6253-a85a-5608-971e-8fd5e828c136
-- title:
--   Zeta Nonvanishing Criteria: le div add one or add le
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the le div add one or add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L81-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L81-L105

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_eb.hex_81.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_DistinguishedPowMemSpanOfTrichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.le_div_add_one_or_add_le (m r T L : ℕ) (hm : 1 ≤ m) (hL : ∀ K, r * (m + 1) ≤ K * m → L ≤ K) :
    L ≤ T / m + 1 ∨ L + T ≤ T / m + 1 + (m * r + r) := by sorry
