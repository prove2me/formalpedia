-- Prove2me | Theorems.hex_ba.hex_af.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_pf_GBump
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.pf_GBump
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:20:33.511034+00:00
-- url     : https://prove2.me/theorems/baaff168-85fb-5a31-9a01-2e07ff43598b
-- title:
--   Smooth Partition Unity Basic: pf GBump
-- statement:
--   The Smooth Partition Unity Basic construction uses the pf GBump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GbGSmooth.lean#L70-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GbGSmooth.lean#L70-L220

import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_Smoothing
import Definitions.hex_d1.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GbGSmooth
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

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.pf_GBump : GBump := by sorry
