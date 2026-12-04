-- Prove2me | Theorems.hex_c2.hex_0c.Thm_Formalism_L2_SG_Pf_BesselExpansion_uniformTheoremB_of_local_frame
-- name    : Formalism.L2.SG.Pf.BesselExpansion.uniformTheoremB_of_local_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:27:55.887718+00:00
-- url     : https://prove2.me/theorems/c20cd523-3369-5431-be2c-307c9c00f6c1
-- title:
--   Bessel Expansion: uniform Theorem B of local frame
-- statement:
--   The Bessel Expansion construction uses the uniform Theorem B of local frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/UniformTheoremBOfLocalFrame.lean#L300-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/UniformTheoremBOfLocalFrame.lean#L300-L300

import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Definitions.hex_09.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceExpansion
import Definitions.hex_65.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UniformTheoremBOfLocalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames

theorem Formalism.L2.SG.Pf.BesselExpansion.uniformTheoremB_of_local_frame (h : BesselExpansionLocalFrame) : WeightedBoundRotatedUniform := by sorry
