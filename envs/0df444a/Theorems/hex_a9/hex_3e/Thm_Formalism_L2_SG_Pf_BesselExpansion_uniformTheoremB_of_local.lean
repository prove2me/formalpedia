-- Prove2me | Theorems.hex_a9.hex_3e.Thm_Formalism_L2_SG_Pf_BesselExpansion_uniformTheoremB_of_local
-- name    : Formalism.L2.SG.Pf.BesselExpansion.uniformTheoremB_of_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:33:00.170221+00:00
-- url     : https://prove2.me/theorems/a93e90a4-6fc8-58cb-8e4d-d31f38e3c9d4
-- title:
--   Bessel Expansion: uniform Theorem B of local
-- statement:
--   The Bessel Expansion construction uses the uniform Theorem B of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BesselExpansion.lean#L268-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BesselExpansion.lean#L268-L274

import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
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

theorem Formalism.L2.SG.Pf.BesselExpansion.uniformTheoremB_of_local (h : BesselExpansionLocal) : WeightedBoundRotatedUniform := by sorry
