-- Prove2me | Theorems.hex_9d.hex_f7.Thm_PositivityTheory_Rg_Sw_AbsSt_tsGen_of
-- name    : PositivityTheory.Rg.Sw.AbsSt.tsGen_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:17:20.02714+00:00
-- url     : https://prove2.me/theorems/9df74a69-a2ab-5d6d-95f9-1360f84cf449
-- title:
--   Abs St: ts Gen of
-- statement:
--   The Abs St construction uses the ts Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/TsGenOf.lean#L19-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/TsGenOf.lean#L19-L229

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_a5.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_IteratedDerivOfReal
import Definitions.hex_ab.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_IteratedDerivSumOn
import Definitions.hex_33.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousOnTwistedSectionCompact
import Definitions.hex_93.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SphericalCharacterInvMul
import Definitions.hex_f3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMemFinDimSubspace
import Definitions.hex_aa.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TsGenOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
set_option maxHeartbeats 1600000

theorem PositivityTheory.Rg.Sw.AbsSt.tsGen_of (hD : CayleyBlocksInvertible) (hK : KAK) (hM : Mult) (hS : SecZero) (hDF : DerivativeVacuumDilations)
    (hH : HolParam) (hLC : LC) (hT : TSBFacts) : TSGen := by sorry
