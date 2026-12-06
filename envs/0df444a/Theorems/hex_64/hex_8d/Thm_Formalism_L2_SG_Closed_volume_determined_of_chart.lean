-- Prove2me | Theorems.hex_64.hex_8d.Thm_Formalism_L2_SG_Closed_volume_determined_of_chart
-- name    : Formalism.L2.SG.Closed.volume_determined_of_chart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:33:52.344047+00:00
-- url     : https://prove2.me/theorems/648d1651-79a1-58b3-886c-24e16bb46dba
-- title:
--   Closed: volume determined of chart
-- statement:
--   The Closed construction uses the volume determined of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/VolumeDeterminedOfChart.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/VolumeDeterminedOfChart.lean#L9-L11

import Definitions.hex_97.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolIdxFinP
import Definitions.hex_91.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlkOfOfPtEntry
import Definitions.hex_25.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerLatticeCoordinatesOf
import Definitions.hex_ff.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
import Definitions.hex_be.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolOne3CHolds
import Definitions.hex_72.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_VolumeDeterminedOfChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed

theorem Formalism.L2.SG.Closed.volume_determined_of_chart (hC : Formalism.L2.SG.NGCut.StabilizerCovolume.ChartC) : Formalism.L2.SG.VolPin.VolumeOddGeneric := by sorry
