-- Prove2me | Theorems.hex_83.hex_a0.Thm_GlobalTheory_Core_Deg_termSumBound_of_pairsAmplitude
-- name    : GlobalTheory.Core.Deg.termSumBound_of_pairsAmplitude
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:16:59.924314+00:00
-- url     : https://prove2.me/theorems/83a09d4a-a6f9-5c38-8562-e48304bc2282
-- title:
--   Deg: term Sum Bound of pairs Amplitude
-- statement:
--   The Deg construction uses the term Sum Bound of pairs Amplitude property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TermSumBoundOfPairsAmplitude.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TermSumBoundOfPairsAmplitude.lean#L11-L26

import Mathlib
import Definitions.hex_94.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TermSumBoundOfPairsAmplitude
import Definitions.hex_12.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanDiagonalOfConditions
import Definitions.hex_91.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqWire
import Definitions.hex_3a.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FullExistsTiedHolds
import Definitions.hex_d7.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TermSumBoundOfPairsAmplitude
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Deg

theorem GlobalTheory.Core.Deg.termSumBound_of_pairsAmplitude : TermSumBoundOfPairsAmplitude := by sorry
