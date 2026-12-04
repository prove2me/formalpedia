-- Prove2me | Theorems.hex_b4.hex_2a.Thm_Formalism_L2_KerInert_waPlaces_hyp_std
-- name    : Formalism.L2.KerInert.waPlaces_hyp_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:29.152257+00:00
-- url     : https://prove2.me/theorems/b42a6c9b-2840-5d4e-aece-8ea4be4e1043
-- title:
--   Ker Inert: wa Places hyp std
-- statement:
--   The Ker Inert construction uses the wa Places hyp std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L264-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L264-L272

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

theorem Formalism.L2.KerInert.waPlaces_hyp_std (p n : ℕ) :
    ∀ P : Ideal (𝓞 E), P.IsMaximal → (p : 𝓞 E) ∈ P →
      ∃ g ∈ PI.UG.isom (PI.UG.hStd E n),
        PI.UG.gmap g (PI.UG.loc (K := E) P (PI.UG.stdLat E n)) = PI.UG.loc (K := E) P (PI.UG.stdLat E n) := by sorry
