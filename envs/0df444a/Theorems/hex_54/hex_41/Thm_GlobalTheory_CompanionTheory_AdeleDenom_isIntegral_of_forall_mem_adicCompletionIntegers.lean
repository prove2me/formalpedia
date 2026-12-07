-- Prove2me | Theorems.hex_54.hex_41.Thm_GlobalTheory_CompanionTheory_AdeleDenom_isIntegral_of_forall_mem_adicCompletionIntegers
-- name    : GlobalTheory.CompanionTheory.AdeleDenom.isIntegral_of_forall_mem_adicCompletionIntegers
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:25:58.046132+00:00
-- url     : https://prove2.me/theorems/5441d96e-de4e-5250-b88c-4236a3fb6618
-- title:
--   Adele Denom: is Integral of forall mem adic Completion Integers
-- statement:
--   The Adele Denom construction uses the is Integral of forall mem adic Completion Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactFiniteAdelicDenominator.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactFiniteAdelicDenominator.lean#L19-L27

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_e9.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFrameIdem
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_5d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNsmulPaddedLatticeMemBasisProduct
import Definitions.hex_98.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFiniteAdelicDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdeleDenom
open IsDedekindDomain

theorem GlobalTheory.CompanionTheory.AdeleDenom.isIntegral_of_forall_mem_adicCompletionIntegers {F : Type} [Field F] [NumberField F] (f : F)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), (f : v.adicCompletion F) ∈ HeightOneSpectrum.adicCompletionIntegers F v) :
    IsIntegral ℤ f := by sorry
