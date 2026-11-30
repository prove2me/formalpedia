-- Prove2me | Theorems.hex_9b.hex_01.Thm_GlobalTheory_CmHermitianRankFrames_cm_herm_rank_frames
-- name    : GlobalTheory.CmHermitianRankFrames.cm_herm_rank_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:17:23.190729+00:00
-- url     : https://prove2.me/theorems/9b0150ed-7cc8-5d90-ae1f-198eed45673c
-- title:
--   Cm Hermitian Rank Frames: cm herm rank frames
-- statement:
--   The Cm Hermitian Rank Frames construction uses the cm herm rank frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FourMulAddFiveLeRank.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FourMulAddFiveLeRank.lean#L24-L26

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_4c.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SiegelWeilNarrowOfWide
import Definitions.hex_70.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepSize
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_1a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FourMulAddFiveLeRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CmHermitianRankFrames

theorem GlobalTheory.CmHermitianRankFrames.cm_herm_rank_frames : ∀ (D : Formalism.BasicNotions.D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D), IsCMExt X.B.I.F X.B.I.E X.B.I.cm.sig ∧ IsHermND X.B.I.cm.sig X.B.I.J ∧ 4 * D.R.rS + 5 ≤ X.B.I.n ∧ ∀ u, ∃ T : X.B.I.F, (Formalism.L2.SG.TypedSets.frameOf X u).IsStd X.B.I.cm.sig X.B.I.J T := by sorry
