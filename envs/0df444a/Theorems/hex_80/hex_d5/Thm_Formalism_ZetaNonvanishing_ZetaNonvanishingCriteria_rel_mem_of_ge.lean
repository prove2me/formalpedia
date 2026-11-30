-- Prove2me | Theorems.hex_80.hex_d5.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_rel_mem_of_ge
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.rel_mem_of_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:46:41.423747+00:00
-- url     : https://prove2.me/theorems/80d5f5a9-3aad-45fc-954c-5721d3d92a80
-- title:
--   Zeta Nonvanishing Criteria: rel mem of ge
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the rel mem of ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L18-L25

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

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.rel_mem_of_ge {X l : A} {M η E : ℕ} (c a i : ℕ) (ha : M ≤ a) (hi : η ≤ i) :
    l ^ c * X ^ a * (X + l) ^ i ∈ Ideal.span {l ^ E, X ^ M * (X + l) ^ η} := by sorry
