-- Prove2me | Theorems.hex_b8.hex_8e.Thm_Formalism_ExponentWindows_E_CL_extL_cst
-- name    : Formalism.ExponentWindows.E.CL.extL_cst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:32:22.672221+00:00
-- url     : https://prove2.me/theorems/b88ebab0-08c8-5114-9dd9-71749a7ebb20
-- title:
--   CL: ext L cst
-- statement:
--   The CL construction uses the ext L cst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L322-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L322-L328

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

theorem Formalism.ExponentWindows.E.CL.extL_cst {r₁ r₂ : ℕ} (f : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O)) (v : Fin r₁ → O) :
    extL f (cst v) = cst (f v) := by sorry
