-- Prove2me | Theorems.hex_59.hex_77.Thm_Formalism_L2_KerInert_wa_unitary
-- name    : Formalism.L2.KerInert.wa_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:14:56.499481+00:00
-- url     : https://prove2.me/theorems/59777816-4696-5f50-bb30-f4a425f8cc00
-- title:
--   Ker Inert: wa unitary
-- statement:
--   The Ker Inert construction uses the wa unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L154-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L154-L169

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

theorem Formalism.L2.KerInert.wa_unitary {n : ℕ} (g : PI.UG.Sp E n ≃ₗ[E] PI.UG.Sp E n) (hg : g ∈ PI.UG.isom (PI.UG.hStd E n)) :
    LinearMap.toMatrix' (g : PI.UG.Sp E n →ₗ[E] PI.UG.Sp E n) ∈ Matrix.unitaryGroup (Fin n) E := by sorry
