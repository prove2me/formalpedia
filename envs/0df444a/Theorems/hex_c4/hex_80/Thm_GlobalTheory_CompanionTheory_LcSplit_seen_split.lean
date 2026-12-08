-- Prove2me | Theorems.hex_c4.hex_80.Thm_GlobalTheory_CompanionTheory_LcSplit_seen_split
-- name    : GlobalTheory.CompanionTheory.LcSplit.seen_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T22:08:06.775592+00:00
-- url     : https://prove2.me/theorems/c480fd7b-b072-5ec9-86be-b5608510ea30
-- title:
--   Lc Split: seen split
-- statement:
--   The Lc Split construction uses the seen split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalComparisonSplit.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalComparisonSplit.lean#L65-L69

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_47.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGoodReduction
import Definitions.hex_53.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairLocalAuxiliaryStatement
import Definitions.hex_73.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairInvolutionContinuous
import Definitions.hex_ac.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceLocalElement
import Definitions.hex_63.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedOrbitalPairConvolutionStatement
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PLocPrjGOfNotMem
import Definitions.hex_f0.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComparisonSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LcSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.LcSplit.seen_split (φ₁ φ₂ : ∀ w : Pl E, GLw a w × GLw b w → ℂ) (w : Pl E) (hs : IsSplitAt w) :
    seen φ₁ φ₂ w = fun y => hint (K2 a b w) fun z => φ₁ w z * φ₂ w (z⁻¹ * y) := by sorry
