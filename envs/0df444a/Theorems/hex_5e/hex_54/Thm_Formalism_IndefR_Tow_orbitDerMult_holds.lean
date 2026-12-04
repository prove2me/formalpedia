-- Prove2me | Theorems.hex_5e.hex_54.Thm_Formalism_IndefR_Tow_orbitDerMult_holds
-- name    : Formalism.IndefR.Tow.orbitDerMult_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:34:51.806001+00:00
-- url     : https://prove2.me/theorems/5e54d750-4a61-58af-b95d-1525cbab9649
-- title:
--   Tow: orbit Der Mult holds
-- statement:
--   The Tow construction uses the orbit Der Mult holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/OrbStPf.lean#L145-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/OrbStPf.lean#L145-L200

import Definitions.hex_b6.hex_88.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbitDerMult
import Definitions.hex_32.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_MemSpanSmoothVec
import Definitions.hex_44.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbStPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult MeasureTheory
open scoped ContDiff Matrix Topology
open Asymptotics
open Formalism Formalism.IndefR Formalism.IndefR.Tow
open OrbStPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Tow.orbitDerMult_holds (D : D7) : OrbitDerMult D := by sorry
