-- Prove2me | Theorems.hex_9e.hex_25.Thm_GlobalTheory_Mem_An_JacobiMean_twisted_sum_le
-- name    : GlobalTheory.Mem.An.JacobiMean.twisted_sum_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:46:02.767131+00:00
-- url     : https://prove2.me/theorems/9e2571c7-6cf6-5cb6-a876-33f41155db11
-- title:
--   Jacobi Mean: twisted sum le
-- statement:
--   The Jacobi Mean construction uses the twisted sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquarefreePrimeSumExceptional.lean#L346-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquarefreePrimeSumExceptional.lean#L346-L408

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_8e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJacobiSymEqNegOne
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.JacobiMean
open Formalism.HermitianLattices.GL2PrimeSums (Li Emain PP)

theorem GlobalTheory.Mem.An.JacobiMean.twisted_sum_le {m₀ a₀ s : ℕ} [NeZero (m₀ * s)] {lo X ρ δ : ℝ} (hm : 8 ≤ m₀) (ha : Nat.Coprime a₀ m₀)
    (h1 : 1 < s) (ho : Odd s) (hsq : Squarefree s) (hc : Nat.Coprime s m₀)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) (hδ : δ ≤ 1 / 2) (hX : 16 ≤ X) (hlo : 24 * X ^ (lo - 1) ≤ δ)
    (hT : ∀ (b : ℕ) (θ : ℤ) (β : ℝ), Nat.Coprime b (m₀ * s) →
      ((θ = 0 ∧ ∀ (χ : DirichletCharacter ℂ (m₀ * s)) (β' : ℝ), ¬ IsExcRat χ β') ∨
        ∃ χ : DirichletCharacter ℂ (m₀ * s), IsExcRat χ β ∧ χ (b : ZMod (m₀ * s)) = (θ : ℂ)) →
      |((m₀ * s).totient : ℝ) * (((Icc 1 ⌊X⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD m₀ * s])).card : ℝ) - Emain θ β X| ≤
        ρ * Emain θ β X)
    (hE : ¬ Exc m₀ a₀ lo s) :
    |∑ p ∈ (Icc 1 ⌊X⌋₊).filter (fun p => p.Prime ∧ p ≡ a₀ [MOD m₀]), (jacobiSym (p : ℤ) s : ℝ)| ≤
      (2 * ρ + 4 * δ) * (((Icc 1 ⌊X⌋₊).filter (fun p => p.Prime ∧ p ≡ a₀ [MOD m₀])).card : ℝ) := by sorry
