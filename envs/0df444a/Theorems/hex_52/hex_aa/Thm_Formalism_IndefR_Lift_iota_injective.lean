-- Prove2me | Theorems.hex_52.hex_aa.Thm_Formalism_IndefR_Lift_iota_injective
-- name    : Formalism.IndefR.Lift.iota_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:28:36.715582+00:00
-- url     : https://prove2.me/theorems/52aa5a1a-8188-52c8-9074-128e17750c43
-- title:
--   Lift: iota injective
-- statement:
--   The Lift construction uses the iota injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/OrthogonalComplementCharacterisation.lean#L145-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/OrthogonalComplementCharacterisation.lean#L145-L150

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.IndefR Formalism.IndefR.Lift
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

theorem Formalism.IndefR.Lift.iota_injective (dn : M →ₗ[ℂ] N) (V0 : Submodule ℂ M) : Function.Injective (iota dn V0) := by sorry
