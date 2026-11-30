-- Prove2me | Theorems.hex_77.hex_20.Thm_GlobalTheory_PBFg_mk_sum_cocycle
-- name    : GlobalTheory.PBFg.mk_sum_cocycle
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T00:13:33.861425+00:00
-- url     : https://prove2.me/theorems/77207aa2-61f5-5391-9906-a20bc890b55e
-- title:
--   PBFg: mk sum cocycle
-- statement:
--   The PBFg construction uses the mk sum cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullColIsoPbfMap.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullColIsoPbfMap.lean#L65-L71

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_a4.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalHomotopyEquivChainsConstantPresheaf
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturality
import Definitions.hex_77.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvPullbackPgl
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_29.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorial
import Definitions.hex_2b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelwiseEquivalenceIsEquivalence
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullColIsoPbfMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
open GlobalTheory GlobalTheory.PBFg
variable (R : Type) [CommRing R]
open GlobalTheory.EtC.DiscChains

theorem GlobalTheory.PBFg.mk_sum_cocycle {K L : Cx R} {n : ℤ} {ι : Type} [DecidableEq ι] (s : Finset ι) (γ : ι → Cocycle K L n) :
    ∑ j ∈ s, CohomologyClass.mk (γ j) = CohomologyClass.mk (∑ j ∈ s, γ j) := by sorry
