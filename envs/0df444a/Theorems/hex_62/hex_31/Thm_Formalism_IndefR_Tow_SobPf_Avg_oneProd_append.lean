-- Prove2me | Theorems.hex_62.hex_31.Thm_Formalism_IndefR_Tow_SobPf_Avg_oneProd_append
-- name    : Formalism.IndefR.Tow.SobPf.Avg.oneProd_append
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:18:51.828462+00:00
-- url     : https://prove2.me/theorems/623114bc-0ec0-56a1-bbc0-5edb6d4d313f
-- title:
--   Avg: one Prod append
-- statement:
--   The Avg construction uses the one Prod append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/IsUnitDetOfCartan.lean#L101-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/IsUnitDetOfCartan.lean#L101-L109

import Definitions.hex_88.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfA
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
import Definitions.hex_dd.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasFDerivAtIntegralPIter
import Definitions.hex_f2.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsUnitDetOfCartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf Formalism.IndefR.Tow.SobPf.Avg
variable {n : ℕ}

theorem Formalism.IndefR.Tow.SobPf.Avg.oneProd_append {d d' : ℕ} (X : Fin d → Matrix (Fin n) (Fin n) ℂ) (Y : Fin d' → Matrix (Fin n) (Fin n) ℂ)
    (t : Fin d → ℝ) (s : Fin d' → ℝ) :
    oneProd (Fin.append X Y) (Fin.append t s) = oneProd X t * oneProd Y s := by sorry
