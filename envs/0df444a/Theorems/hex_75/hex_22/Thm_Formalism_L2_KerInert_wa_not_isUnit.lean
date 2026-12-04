-- Prove2me | Theorems.hex_75.hex_22.Thm_Formalism_L2_KerInert_wa_not_isUnit
-- name    : Formalism.L2.KerInert.wa_not_isUnit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:14:50.00204+00:00
-- url     : https://prove2.me/theorems/75228ed2-aca6-551a-b8f8-cb38f8501c49
-- title:
--   Ker Inert: wa not is Unit
-- statement:
--   The Ker Inert construction uses the wa not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L62-L70

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_9a.hex_a6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnimodGenus
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.KerInert.wa_not_isUnit (p : ℕ) (hp : p.Prime) : ¬ IsUnit (p : 𝓞 E) := by sorry
