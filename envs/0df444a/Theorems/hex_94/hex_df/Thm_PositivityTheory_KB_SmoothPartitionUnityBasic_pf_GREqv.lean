-- Prove2me | Theorems.hex_94.hex_df.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_pf_GREqv
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.pf_GREqv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:21:15.160383+00:00
-- url     : https://prove2.me/theorems/94df3a20-a893-51c3-a85e-435da97b1a69
-- title:
--   Smooth Partition Unity Basic: pf GREqv
-- statement:
--   The Smooth Partition Unity Basic construction uses the pf GREqv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/RhoNonneg.lean#L113-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/RhoNonneg.lean#L113-L129

import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_Smoothing
import Definitions.hex_e9.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_RhoNonneg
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
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.pf_GREqv : GREqv := by sorry
