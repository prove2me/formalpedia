-- Prove2me | Theorems.hex_bb.hex_97.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_numC_cubic
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.numC_cubic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:48:54.1164+00:00
-- url     : https://prove2.me/theorems/bb97ec77-7f64-45d9-81a7-57c54596f873
-- title:
--   Zeta Nonvanishing Criteria: num C cubic
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the num C cubic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/RationalTailBoundCubic.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/RationalTailBoundCubic.lean#L24-L27

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_89.hex_a5.Def_Formalism_EisensteinCokernelLengths_RationalTailBound
import Definitions.hex_5c.hex_64.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_RationalTailBoundCubic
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

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.numC_cubic (ℓ : ℝ) (hℓ : 11 ≤ ℓ) :
    8 * (2 * ℓ - 1) * ℓ ^ 2 + 8 * ℓ ^ 2 * (ℓ - 1) + ℓ * (ℓ - 1) ^ 2 ≤ 3111 / 100 * (ℓ - 1) ^ 3 := by sorry
