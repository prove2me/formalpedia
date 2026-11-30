-- Prove2me | Theorems.hex_9b.hex_a5.Thm_Formalism_IndefR_Tow_SobPf_Avg_append_eq_appL
-- name    : Formalism.IndefR.Tow.SobPf.Avg.append_eq_appL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:28:50.929907+00:00
-- url     : https://prove2.me/theorems/9ba5b161-1996-5395-941a-813f4c9a6aed
-- title:
--   Avg: append eq app L
-- statement:
--   The Avg construction uses the append eq app L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/IsUnitDetOfCartan.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/IsUnitDetOfCartan.lean#L121-L126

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

theorem Formalism.IndefR.Tow.SobPf.Avg.append_eq_appL {d d' : ℕ} (t : Fin d → ℝ) (s : Fin d' → ℝ) :
    Fin.append t s = appL d d' t + Fin.append (0 : Fin d → ℝ) s := by sorry
