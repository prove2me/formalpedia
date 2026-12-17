-- Prove2me | Theorems.hex_4a.hex_ee.Thm_Young_Hybrid_e2_family_bound
-- name    : Young.Hybrid.e2_family_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:19:45.424058+00:00
-- url     : https://prove2.me/theorems/4aee6a23-6fe8-54b4-bd71-728c6d39d930
-- title:
--   The shifted-line term of a family of pairs
-- statement:
--   **The shifted-line term of a family of pairs.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `E2Fam`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/E2Fam.lean#L205-L386

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_67.hex_68.Def_Young_Hybrid_E2Fam
import Definitions.hex_54.hex_ab.Def_Young_Hybrid_E2Help
import Definitions.hex_d3.hex_4e.Def_Young_Hybrid_E2Int
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f9.hex_77.Def_Young_Hybrid_SepCore
import Definitions.hex_a6.hex_fc.Def_Young_Hybrid_SepE2
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory Finset
open scoped ComplexConjugate FourierTransform ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.e2_family_bound {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {ι₁ ι₂ : Type} (J₁ : Finset ι₁) (J₂ : Finset ι₂) (q M : ι₁ → ι₂ → ℕ)
      [∀ j₁ j₂, NeZero (q j₁ j₂)] [∀ j₁ j₂, NeZero (M j₁ j₂)]
      (hqM : ∀ j₁ j₂, q j₁ j₂ ∣ M j₁ j₂) (ξ : ∀ j₁ j₂, DirichletCharacter ℂ (q j₁ j₂))
      (Φ₁ : ι₁ → ℕ → ℂ) (Φ₂ : ι₂ → ℕ → ℂ), (∀ j n, ‖Φ₁ j n‖ ≤ 1) → (∀ j n, ‖Φ₂ j n‖ ≤ 1) →
      (∀ j₁ j₂ (n : ℕ), ξ j₁ j₂ n = conj (Φ₁ j₁ n) * Φ₂ j₂ n) →
      ∀ (L₀ : ℕ), (∀ j₁ j₂, EulerSupp (M j₁ j₂) L₀ (ξ j₁ j₂)) →
      ∀ (a : ι₁ → ℕ) (b : ι₂ → ℕ) (q₀ M₀ : ℕ), q₀ ≠ 0 →
      (∀ j₁ j₂, q j₁ j₂ = a j₁ * b j₂ * q₀) →
      (∀ j₁ j₂, (M j₁ j₂).primeFactors =
        (a j₁).primeFactors ∪ ((b j₂).primeFactors ∪ M₀.primeFactors)) →
      (∀ j₁, Disjoint (a j₁).primeFactors M₀.primeFactors) →
      (∀ j₂, Disjoint (b j₂).primeFactors M₀.primeFactors) →
      ∀ {Ra Rb : ℝ}, 0 ≤ Ra → 0 ≤ Rb →
      (∀ j, a j ≠ 0 ∧ (a j : ℝ) ^ (2 * ε - 1) * 2 ^ (a j).primeFactors.card ≤ Ra) →
      (∀ j, b j ≠ 0 ∧ (b j : ℝ) ^ (2 * ε - 1) * 2 ^ (b j).primeFactors.card ≤ Rb) →
      ∀ {s₁ s₂ : Finset ℕ}, s₁ ⊆ L₀.primeFactors → s₂ ⊆ L₀.primeFactors →
      ∀ {N' T' Mφ : ℝ} {φ : ℝ → ℝ}, 0 < N' → 1 ≤ T' → ContDiff ℝ ∞ φ →
      (∀ x, |φ x| ≤ Mφ ∧ |deriv φ x| ≤ Mφ ∧ |deriv (deriv φ) x| ≤ Mφ) →
      (∀ x ∈ tsupport φ, |x| ≤ 2 ∧ T' ≤ 2 * (1 + T' * |x|)) →
      ∀ (C : Finset CopPair) {D₁ D₂ : ℝ},
      (∀ m : ℤ, SideSieve J₁ (blk T' m) (fun j t c ↦ lamC (Φ₁ j) t c)
        (C.filter fun c ↦ Nat.Coprime (xc c) L₀) D₁) →
      (∀ m : ℤ, SideSieve J₂ (blk T' m) (fun j t c ↦ lamC (Φ₂ j) t c)
        (C.filter fun c ↦ Nat.Coprime (xc c) L₀) D₂) →
      ∀ S₁ S₂ : Set ℝ, BilBound J₁ J₂ S₁ S₂
        (fun j₁ t₁ j₂ t₂ ↦ (φ ((t₂ - t₁) / T') : ℂ) *
          e2LineG (q j₁ j₂) (M j₁ j₂) (hqM j₁ j₂) (ξ j₁ j₂) (t₂ - t₁) N' ε s₁ s₂ C
            (Nat.gcd (a j₁) (b j₂)))
        (K₀ * Mφ * N' ^ (1 - ε) * (q₀ : ℝ) ^ (2 * ε - 1) * 2 ^ M₀.primeFactors.card * Ra * Rb *
          T' ^ (2 * ε - 1) * (∏ p ∈ L₀.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹) ^ 2 *
          Real.sqrt D₁ * Real.sqrt D₂) := by sorry
