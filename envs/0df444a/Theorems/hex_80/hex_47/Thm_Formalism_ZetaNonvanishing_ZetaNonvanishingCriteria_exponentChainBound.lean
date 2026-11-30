-- Prove2me | Theorems.hex_80.hex_47.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_exponentChainBound
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.exponentChainBound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:46:39.003447+00:00
-- url     : https://prove2.me/theorems/804709b8-7c94-42b2-bcf9-24c7d8cb0633
-- title:
--   Zeta Nonvanishing Criteria: exponent Chain Bound
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the exponent Chain Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/RationalTailBoundCubic.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/RationalTailBoundCubic.lean#L8-L22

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

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.exponentChainBound : ExponentChainBound := by sorry
