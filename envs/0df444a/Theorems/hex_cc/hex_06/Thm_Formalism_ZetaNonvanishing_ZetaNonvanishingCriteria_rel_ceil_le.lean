-- Prove2me | Theorems.hex_cc.hex_06.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_rel_ceil_le
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.rel_ceil_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:33:28.54208+00:00
-- url     : https://prove2.me/theorems/cc060ae8-ea01-408f-8a83-4219dd183924
-- title:
--   Zeta Nonvanishing Criteria: rel ceil le
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the rel ceil le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L75-L79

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

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.rel_ceil_le (m r K : ℕ) (hm : 1 ≤ m) (h : r * (m + 1) ≤ K * m) :
    ⌈(r : ℝ) * ((m + 1 : ℕ) : ℝ) / (m : ℝ)⌉₊ ≤ K := by sorry
