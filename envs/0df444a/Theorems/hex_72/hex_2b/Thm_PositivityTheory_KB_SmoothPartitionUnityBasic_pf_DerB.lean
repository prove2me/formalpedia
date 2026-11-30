-- Prove2me | Theorems.hex_72.hex_2b.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_pf_DerB
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.pf_DerB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:19:30.707755+00:00
-- url     : https://prove2.me/theorems/722b8d10-3ffa-5566-9bda-abb47b9311d9
-- title:
--   Smooth Partition Unity Basic: pf Der B
-- statement:
--   The Smooth Partition Unity Basic construction uses the pf Der B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/PfDerB.lean#L29-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/PfDerB.lean#L29-L63

import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_Smoothing
import Definitions.hex_54.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_QuadBd
import Definitions.hex_da.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_PfDerB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic.DerivationBounds Filter Topology
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.pf_DerB : DerB := by sorry
