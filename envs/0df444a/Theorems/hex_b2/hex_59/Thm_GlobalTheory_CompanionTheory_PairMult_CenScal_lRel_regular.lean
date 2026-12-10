-- Prove2me | Theorems.hex_b2.hex_59.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_lRel_regular
-- name    : GlobalTheory.CompanionTheory.PairMult.CenScal.lRel_regular
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T21:08:27.411925+00:00
-- url     : https://prove2.me/theorems/b2594e27-25a2-55e9-bac7-ecf884e19b49
-- title:
--   Cen Scal: l Rel regular
-- statement:
--   The Cen Scal construction uses the l Rel regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegRightMulLetterShiftApply.lean#L38-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegRightMulLetterShiftApply.lean#L38-L69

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

theorem GlobalTheory.CompanionTheory.PairMult.CenScal.lRel_regular {lev : Fin n → ℕ} {x : Fin n → Fin n → U} (hx : LevRel lev x) {τ : Fin n → ℂ}
    (hτ : ∀ a c, lev a = lev c → τ a = τ c) : LRel lev (leftMulLetter x) (negRightMulLetterShift x τ) := by sorry
