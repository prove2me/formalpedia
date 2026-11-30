-- Prove2me | Theorems.hex_c9.hex_37.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_pf_GTLip
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.pf_GTLip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:23:21.097053+00:00
-- url     : https://prove2.me/theorems/c9376202-c69a-5594-b6de-a053a51a20fe
-- title:
--   Smooth Partition Unity Basic: pf GTLip
-- statement:
--   The Smooth Partition Unity Basic construction uses the pf GTLip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/RhoNonnegBis.lean#L239-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/RhoNonnegBis.lean#L239-L421

import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_Smoothing
import Definitions.hex_f5.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DotVecMulVec
import Definitions.hex_56.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_RhoNonnegBis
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
open TraceLipschitz
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
set_option maxHeartbeats 1600000

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.pf_GTLip : GTLip := by sorry
