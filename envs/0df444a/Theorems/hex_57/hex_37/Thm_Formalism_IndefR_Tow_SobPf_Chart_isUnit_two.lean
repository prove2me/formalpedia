-- Prove2me | Theorems.hex_57.hex_37.Thm_Formalism_IndefR_Tow_SobPf_Chart_isUnit_two
-- name    : Formalism.IndefR.Tow.SobPf.Chart.isUnit_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:27:47.357676+00:00
-- url     : https://prove2.me/theorems/573780e6-1184-46de-b3e0-90acc1704d2e
-- title:
--   Chart: is Unit two
-- statement:
--   The Chart construction uses the is Unit two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/HasStrictFDerivAtCay.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/HasStrictFDerivAtCay.lean#L18-L23

import Definitions.hex_88.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfA
import Definitions.hex_c8.hex_a8.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasStrictFDerivAtCay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Formalism.IndefR.Tow.SobPf.Chart
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}

theorem Formalism.IndefR.Tow.SobPf.Chart.isUnit_two : IsUnit (1 + 1 : Matrix (Fin n) (Fin n) ℂ) := by sorry
