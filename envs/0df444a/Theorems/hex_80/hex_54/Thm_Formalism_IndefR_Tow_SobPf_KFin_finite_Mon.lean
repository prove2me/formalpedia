-- Prove2me | Theorems.hex_80.hex_54.Thm_Formalism_IndefR_Tow_SobPf_KFin_finite_Mon
-- name    : Formalism.IndefR.Tow.SobPf.KFin.finite_Mon
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:14:59.026247+00:00
-- url     : https://prove2.me/theorems/80541270-9deb-5f32-a696-337258c270a9
-- title:
--   KFin: finite Mon
-- statement:
--   The KFin construction uses the finite Mon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/TotalDegreeBindLe.lean#L99-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/TotalDegreeBindLe.lean#L99-L113

import Definitions.hex_a5.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfHaar
import Definitions.hex_c5.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_TotalDegreeBindLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Formalism.IndefR.Tow.SobPf.KFin
variable {n : ℕ}

theorem Formalism.IndefR.Tow.SobPf.KFin.finite_Mon (n N : ℕ) : (Mon n N).Finite := by sorry
