-- Prove2me | Theorems.hex_73.hex_a9.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_evB_intertwine
-- name    : GlobalTheory.CompanionTheory.PairMult.CenScal.evB_intertwine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T20:47:11.25255+00:00
-- url     : https://prove2.me/theorems/73a96565-147c-5314-b6ce-19dd62c9e445
-- title:
--   Cen Scal: ev B intertwine
-- statement:
--   The Cen Scal construction uses the ev B intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegRightMulLetterShiftApply.lean#L86-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegRightMulLetterShiftApply.lean#L86-L112

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterEnvelopingAlgebraDirectSum
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_2a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicFiniteType
import Definitions.hex_18.hex_66.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSumStatement
import Definitions.hex_78.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegRightMulLetterShiftApply
import Theorems.hex_e3.hex_59.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_X1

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

theorem GlobalTheory.CompanionTheory.PairMult.CenScal.evB_intertwine {W : Type} [AddCommGroup W] [Module ℂ W] {lev : Fin n → ℕ} {x : Fin n → Fin n → U}
    {τ : Fin n → ℂ} (ρ : U →ₐ[ℂ] Module.End ℂ W) (X1 X2 : Fin n → Fin n → Module.End ℂ W) (t : W)
    (hρ : ∀ p q, lev p = lev q → ρ (x p q) = X1 p q)
    (hc : ∀ p q, lev p = lev q → ∀ u, Commute (ρ u) (X2 p q))
    (ht : ∀ p q, lev p = lev q → (X1 p q + X2 p q) t = if p = q then τ p • t else 0)
    (b : FreeAlgebra ℂ (Bool × Fin n × Fin n)) (u : U) :
    evB lev X1 X2 b (ρ u t) = ρ (evB lev (leftMulLetter x) (negRightMulLetterShift x τ) b u) t := by sorry
