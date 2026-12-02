-- Prove2me | Theorems.hex_50.hex_33.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPerTw_twisted_period_of_class_decomposition
-- name    : Formalism.MainNotions.DIV.HookProducts.AdmPerTw.twisted_period_of_class_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T14:49:20.86216+00:00
-- url     : https://prove2.me/theorems/5033f596-6e5e-5303-9827-ea500a8fdad8
-- title:
--   Adm Per Tw: twisted period of class decomposition
-- statement:
--   The Adm Per Tw construction uses the twisted period of class decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPerTw.lean#L49-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPerTw.lean#L49-L71

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
import Definitions.hex_92.hex_96.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPerTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.AdmPerTw
variable {D : D7}

theorem Formalism.MainNotions.DIV.HookProducts.AdmPerTw.twisted_period_of_class_decomposition {Dx : DivX D} {T : TwForms D}
    (h : ∀ u μ, μ ≠ D.what₂.mu0 → Formalism.MainNotions.RT.PeriodPointConditions.PerDecTw D Dx T u μ) : Formalism.MainNotions.WeightDegreeSizes.TwistedPeriodIntegral D Dx T := by sorry
