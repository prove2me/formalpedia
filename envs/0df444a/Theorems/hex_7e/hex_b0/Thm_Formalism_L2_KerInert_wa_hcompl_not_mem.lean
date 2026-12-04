-- Prove2me | Theorems.hex_7e.hex_b0.Thm_Formalism_L2_KerInert_wa_hcompl_not_mem
-- name    : Formalism.L2.KerInert.wa_hcompl_not_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:40:23.046507+00:00
-- url     : https://prove2.me/theorems/7eb0ad86-2a1b-5802-b5ef-0a15cc5c75bc
-- title:
--   Ker Inert: wa hcompl not mem
-- statement:
--   The Ker Inert construction uses the wa hcompl not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L55-L60

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_9a.hex_a6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnimodGenus
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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

theorem Formalism.L2.KerInert.wa_hcompl_not_mem (P : Ideal (𝓞 E)) (hP : P.IsPrime) {s : 𝓞 E}
    (hs : s ∈ PI.UG.hcompl (K := E) P) : s ∉ P := by sorry
