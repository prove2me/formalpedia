-- Prove2me | Theorems.hex_bd.hex_f4.Thm_Formalism_L2_SG_NGCut_StabilizerCovolume_stabilizerLatticeCoordinates_of
-- name    : Formalism.L2.SG.NGCut.StabilizerCovolume.stabilizerLatticeCoordinates_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:35:13.846789+00:00
-- url     : https://prove2.me/theorems/bdf4f70a-2a5e-5be8-a326-e00b14c59a05
-- title:
--   Stabilizer Covolume: stabilizer Lattice Coordinates of
-- statement:
--   The Stabilizer Covolume construction uses the stabilizer Lattice Coordinates of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabilizerLatticeCoordinatesOf.lean#L76-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabilizerLatticeCoordinatesOf.lean#L76-L170

import Mathlib
import Definitions.hex_4b.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UniInjective
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_25.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerLatticeCoordinatesOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.NGCut.SplitEmbedding
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.StabilizerCovolume
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.NGCut.StabilizerCovolume.stabilizerLatticeCoordinates_of (hB : StabilizerLatticeTwistedProduct) : StabilizerLatticeCoordinates := by sorry
