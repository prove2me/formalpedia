-- Prove2me | Theorems.hex_cd.hex_d1.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_pf_GRLip
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.pf_GRLip
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:20:27.366754+00:00
-- url     : https://prove2.me/theorems/cdd1c40b-6281-4bf9-9758-9bdfca0effcb
-- title:
--   Smooth Partition Unity Basic: pf GRLip
-- statement:
--   The Smooth Partition Unity Basic construction uses the pf GRLip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/PfGRLip.lean#L364-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/PfGRLip.lean#L364-L499

import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_Smoothing
import Definitions.hex_f5.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DotVecMulVec
import Definitions.hex_78.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GeomQuarter
import Definitions.hex_4c.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_PfGRLip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic
open TraceLipschitz GeometricWindowBounds
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
set_option maxHeartbeats 1000000

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.pf_GRLip : GRLip := by sorry
