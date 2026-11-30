-- Prove2me | Theorems.hex_7f.hex_d7.Thm_GlobalTheory_OmegaSplit_norm_sg
-- name    : GlobalTheory.OmegaSplit.norm_sg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:14:47.06222+00:00
-- url     : https://prove2.me/theorems/7fd7845e-f9c6-46c3-909e-b3cf23a9d8c2
-- title:
--   Omega Split: norm sg
-- statement:
--   The Omega Split construction uses the norm sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryLieVolumeBallSplitBasisVector.lean#L129-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryLieVolumeBallSplitBasisVector.lean#L129-L130

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_56.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryLieVolumeBallSplitBasisVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.OmegaSplit
variable {P Q P' Q' : ℕ}

theorem GlobalTheory.OmegaSplit.norm_sg (i : Fin P ⊕ Fin Q) : ‖(sg i : ℂ)‖ = 1 := by sorry
