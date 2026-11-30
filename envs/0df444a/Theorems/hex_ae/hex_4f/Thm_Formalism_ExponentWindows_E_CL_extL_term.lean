-- Prove2me | Theorems.hex_ae.hex_4f.Thm_Formalism_ExponentWindows_E_CL_extL_term
-- name    : Formalism.ExponentWindows.E.CL.extL_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:30:49.51589+00:00
-- url     : https://prove2.me/theorems/ae4f7a87-412b-41d1-bb9d-05d986e7e84c
-- title:
--   CL: ext L term
-- statement:
--   The CL construction uses the ext L term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L361-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L361-L364

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.CL
open PowerSeries
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.E.CL.extL_term {r₁ r₂ : ℕ} (prL : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O)) (a : PowerSeries O) (e : O)
    {v₁ : Fin r₁ → O} {v : Fin r₂ → O} (h : prL v₁ = e • v) :
    extL prL (a • cst v₁) = C e • (a • cst v) := by sorry
