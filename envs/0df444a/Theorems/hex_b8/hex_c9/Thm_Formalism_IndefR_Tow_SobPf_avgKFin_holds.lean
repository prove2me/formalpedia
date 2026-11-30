-- Prove2me | Theorems.hex_b8.hex_c9.Thm_Formalism_IndefR_Tow_SobPf_avgKFin_holds
-- name    : Formalism.IndefR.Tow.SobPf.avgKFin_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:28:48.680258+00:00
-- url     : https://prove2.me/theorems/b8c9e262-9e27-5752-acd4-48c45353f7c8
-- title:
--   Sob Pf: avg KFin holds
-- statement:
--   The Sob Pf construction uses the avg KFin holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfKFin.lean#L81-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfKFin.lean#L81-L81

import Definitions.hex_c5.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_TotalDegreeBindLe
import Definitions.hex_22.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKFin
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

theorem Formalism.IndefR.Tow.SobPf.avgKFin_holds : AvgKFin := by sorry
