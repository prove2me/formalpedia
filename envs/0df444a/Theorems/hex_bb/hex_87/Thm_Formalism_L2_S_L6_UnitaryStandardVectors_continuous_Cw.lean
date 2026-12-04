-- Prove2me | Theorems.hex_bb.hex_87.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_continuous_Cw
-- name    : Formalism.L2.S.L6.UnitaryStandardVectors.continuous_Cw
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:30:07.687611+00:00
-- url     : https://prove2.me/theorems/bb8791d7-03e3-5b34-9e4c-8268d3bea7fa
-- title:
--   Unitary Standard Vectors: continuous Cw
-- statement:
--   The Unitary Standard Vectors construction uses the continuous Cw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ContinuousCw.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ContinuousCw.lean#L27-L33

import Mathlib
import Definitions.hex_c0.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ContinuousAdjugate
import Definitions.hex_49.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ContinuousCw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix Topology
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.L6 Formalism.L2.S.L6.UnitaryStandardVectors
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.Carrier.JointQuot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.S.L6.UnitaryStandardVectors.continuous_Cw (w : Point D.host.E (D.R.rS + 1)) : Continuous fun c : FreeE w → ℂ => Cw w c := by sorry
