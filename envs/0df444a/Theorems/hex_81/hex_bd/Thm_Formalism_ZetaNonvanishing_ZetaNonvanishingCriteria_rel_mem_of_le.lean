-- Prove2me | Theorems.hex_81.hex_bd.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_rel_mem_of_le
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.rel_mem_of_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:32:00.572491+00:00
-- url     : https://prove2.me/theorems/81bd87e6-5392-4d88-aa1d-8a1571e1d022
-- title:
--   Zeta Nonvanishing Criteria: rel mem of le
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the rel mem of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L11-L16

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
variable {A : Type} [CommRing A]

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.rel_mem_of_le {X l : A} {M η E : ℕ} (c a i : ℕ) (h : E ≤ c) :
    l ^ c * X ^ a * (X + l) ^ i ∈ Ideal.span {l ^ E, X ^ M * (X + l) ^ η} := by sorry
