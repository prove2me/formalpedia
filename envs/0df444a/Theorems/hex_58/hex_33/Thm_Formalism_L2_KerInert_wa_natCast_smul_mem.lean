-- Prove2me | Theorems.hex_58.hex_33.Thm_Formalism_L2_KerInert_wa_natCast_smul_mem
-- name    : Formalism.L2.KerInert.wa_natCast_smul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:24.896504+00:00
-- url     : https://prove2.me/theorems/58332052-7b85-571c-bb17-de1589982c1f
-- title:
--   Ker Inert: wa nat Cast smul mem
-- statement:
--   The Ker Inert construction uses the wa nat Cast smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L72-L75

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

theorem Formalism.L2.KerInert.wa_natCast_smul_mem {n : ℕ} (N : Submodule (𝓞 E) (PI.UG.Sp E n)) (d : ℕ) {z : PI.UG.Sp E n} (hz : z ∈ N) :
    (d : E) • z ∈ N := by sorry
