-- Prove2me | Theorems.hex_c0.hex_a0.Thm_GlobalTheory_CompanionTheory_SplitConvTw_emb_fst
-- name    : GlobalTheory.CompanionTheory.SplitConvTw.emb_fst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:53:41.465536+00:00
-- url     : https://prove2.me/theorems/c0a09d40-db45-5487-a0e1-6186e16d7683
-- title:
--   Split Conv Tw: emb fst
-- statement:
--   The Split Conv Tw construction uses the emb fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistBijective.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistBijective.lean#L21-L21

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_75.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevel
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_0d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistBijective
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitConvTw
variable {H : Type} [Group H]

theorem GlobalTheory.CompanionTheory.SplitConvTw.emb_fst (σ : H →* H) (d g : H) : (emb σ d g).1 = g := by sorry

attribute [defeq] GlobalTheory.CompanionTheory.SplitConvTw.emb_fst
