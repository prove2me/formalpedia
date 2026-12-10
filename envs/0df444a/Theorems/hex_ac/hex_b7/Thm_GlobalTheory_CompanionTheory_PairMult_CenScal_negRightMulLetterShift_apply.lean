-- Prove2me | Theorems.hex_ac.hex_b7.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_negRightMulLetterShift_apply
-- name    : GlobalTheory.CompanionTheory.PairMult.CenScal.negRightMulLetterShift_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T20:48:42.928085+00:00
-- url     : https://prove2.me/theorems/acb76bd0-863d-5637-b44b-48e92d7d5959
-- title:
--   Cen Scal: neg Right Mul Letter Shift apply
-- statement:
--   The Cen Scal construction uses the neg Right Mul Letter Shift apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegRightMulLetterShiftApply.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegRightMulLetterShiftApply.lean#L29-L32

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterEnvelopingAlgebraDirectSum
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_2a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicFiniteType
import Definitions.hex_18.hex_66.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSumStatement
import Definitions.hex_78.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegRightMulLetterShiftApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.PairMult
noncomputable section
open Finset
open Formalism.REAL (GlRel qdet qminor Tm)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.CenScal
variable {n : ℕ}
variable {U : Type} [Ring U] [Algebra ℂ U]

theorem GlobalTheory.CompanionTheory.PairMult.CenScal.negRightMulLetterShift_apply (x : Fin n → Fin n → U) (τ : Fin n → ℂ) (p q : Fin n) (u : U) :
    negRightMulLetterShift x τ p q u = -(u * x p q) + if p = q then τ p • u else 0 := by sorry
