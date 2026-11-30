-- Prove2me | Theorems.hex_a9.hex_eb.Thm_MassDataLevelSSteps_LatW_Kf_eq
-- name    : MassDataLevelSSteps.LatW.Kf_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:52:44.245128+00:00
-- url     : https://prove2.me/theorems/a9eb4b81-940c-5159-b086-b1b72576021e
-- title:
--   Lat W: Kf eq
-- statement:
--   The Lat W construction uses the Kf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LatAdapted.lean#L111-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LatAdapted.lean#L111-L120

import Mathlib
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_2a.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatAdapted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps MassDataLevelSSteps.LatW
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)

theorem MassDataLevelSSteps.LatW.Kf_eq :
    Kf X.B.I.cm.sig X.B.I.J (LX X ∪ LW X ∪ LY X) = Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) := by sorry
