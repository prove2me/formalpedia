-- Prove2me | Theorems.hex_b3.hex_ff.Thm_Young_Hybrid_config_bound
-- name    : Young.Hybrid.config_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:30.836466+00:00
-- url     : https://prove2.me/theorems/b3ffbb67-4879-5091-b5e9-db4ded03a128
-- title:
--   The bound for one outer tuple
-- statement:
--   **The bound for one outer tuple**, for a kernel $H(\nu _1, \theta _1, \nu _2, \theta _2)$ (the sum over the inner data already carried out). For each $(r', k')$, $H$ may be replaced by a configuration kernel $G(\gamma , \psi _1, \psi _2, \gamma _k, \varphi _1, \varphi _2)$ that agrees with it when $\psi ̄_1\psi _2$ and $\varphi ̄_1\varphi _2$ are primitive.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Glue411`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Glue411.lean#L98-L210

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_76.hex_73.Def_Young_Hybrid_Glue411
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_f9.hex_a1.Def_Young_Hybrid_PairAvgBound
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem Young.Hybrid.config_bound {R k : ℕ} [NeZero R] [NeZero k]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ k → DirichletCharacter ℂ R →
      DirichletCharacter ℂ k → ℂ)
    (N₁ N₂ : DirichletCharacter ℂ R → DirichletCharacter ℂ k → ℝ) (hN₁ : ∀ ν θ, 0 ≤ N₁ ν θ)
    (hN₂ : ∀ ν θ, 0 ≤ N₂ ν θ) (Bc : ℕ → ℕ → ℝ)
    (hB0 : ∀ r' ∈ R.divisors, ∀ k' ∈ k.divisors, 0 ≤ Bc r' k')
    (hH : ∀ r' (hr : r' ∈ R.divisors) k' (hk : k' ∈ k.divisors),
      haveI : NeZero r' := ⟨(Nat.pos_of_mem_divisors hr).ne'⟩
      haveI : NeZero k' := ⟨(Nat.pos_of_mem_divisors hk).ne'⟩
      ∃ G : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' →
          DirichletCharacter ℂ k → DirichletCharacter ℂ k' → DirichletCharacter ℂ k' → ℂ,
        (∀ γ ψ₁ ψ₂ γk φ₁ φ₂, (ψ₁⁻¹ * ψ₂).IsPrimitive → (φ₁⁻¹ * φ₂).IsPrimitive →
          H (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ₁)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ₁)
            (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ₂)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ₂) = G γ ψ₁ ψ₂ γk φ₁ φ₂) ∧
      ∀ (γ : DirichletCharacter ℂ R) (γk : DirichletCharacter ℂ k)
        (w₁ w₂ : DirichletCharacter ℂ r' → ℂ) (v₁ v₂ : DirichletCharacter ℂ k' → ℂ),
        (∀ ψ, ‖w₁ ψ‖ ≤ 1) → (∀ ψ, ‖w₂ ψ‖ ≤ 1) → (∀ φ, ‖v₁ φ‖ ≤ 1) → (∀ φ, ‖v₂ φ‖ ≤ 1) →
        ‖∑ φ₁, ∑ φ₂, conj (v₁ φ₁) * v₂ φ₂ * ∑ ψ₁, ∑ ψ₂, conj (w₁ ψ₁) * w₂ ψ₂ *
          G γ ψ₁ ψ₂ γk φ₁ φ₂‖ ≤
        Bc r' k' *
          Real.sqrt (∑ φ, ∑ ψ, N₁ (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ)) *
          Real.sqrt (∑ φ, ∑ ψ, N₂ (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ))) :
    ‖∑ r' ∈ R.divisors.attach, pairAvgD R (fun ν₁ ν₂ ↦ ∑ k' ∈ k.divisors.attach,
        pairAvgD k (fun θ₁ θ₂ ↦ H ν₁ θ₁ ν₂ θ₂) k' k'.2) r' r'.2‖ ≤
      ∑ r' ∈ R.divisors, ∑ k' ∈ k.divisors, (#r'.divisors : ℝ) * (#k'.divisors : ℝ) * Bc r' k' *
        Real.sqrt (∑ ν, ∑ θ, N₁ ν θ) * Real.sqrt (∑ ν, ∑ θ, N₂ ν θ) := by sorry
