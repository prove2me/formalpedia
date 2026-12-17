-- Prove2me | Theorems.hex_61.hex_80.Thm_AtomicOrbitalSim_endmatter_lambda_min_lower_bound
-- name    : AtomicOrbitalSim.endmatter_lambda_min_lower_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:34.158982+00:00
-- url     : https://prove2.me/theorems/61803802-98da-5c1c-bfa2-9d9dbf5eb4d8
-- title:
--   Lower bound on $\lambda_{\min}(S)$ (End Matter): on-site orthogonal orbitals give $\lambda_{\min}(S)\ge1-\frac{16\pi\beta^2L}{\zeta^3}d!(\frac{12}{\delta\zeta})^de^{-\zeta\delta/4}$
-- statement:
--   Let $1\le d\le3$, $L\ge1$, $\beta,\zeta,\delta>0$, and let the nuclei $r_1,\dots,r_n\in\mathbb R^3$ form a $d$-dimensional configuration with $\min_{I\ne J}|r_I-r_J|\ge\delta$. Let $\chi_{Ii}\in L^2(\mathbb R^3)$ ($I\in[n]$, $i\in[L]$) be normalized, satisfy the decay property (2) around $r_I$, and be on-site orthogonal ($\langle\chi_{Ii}|\chi_{Ij}\rangle=0$ for $i\ne j$). Then the Gram matrix $S$ satisfies
--   $$\lambda_{\min}(S)\ge1-\frac{16\pi\beta^2L}{\zeta^3}\,d!\Big(\frac{12}{\delta\zeta}\Big)^de^{-\zeta\delta/4},$$
--   i.e. $\langle v,Sv\rangle\ge\big(1-\frac{16\pi\beta^2L}{\zeta^3}d!(\frac{12}{\delta\zeta})^de^{-\zeta\delta/4}\big)\|v\|^2$ for every real vector $v$. The bound holds for all $n$.
--
--   Differences from the source:
--   - generalization: atomic orbitals (Definition 1, which includes λ_min(S) ≥ A) → normalized L² functions with the decay property (2); no λ_min hypothesis; reason: the statement is a lower bound on λ_min(S) and its proof (Lemma 9 and Gershgorin) does not use (3); atomic-orbital sets are an instance
--   - reading: nuclei 'arranged in a d-dimensional configuration' (never defined in the paper) → IsDimConfig d r: the affine span of r_1, …, r_n has dimension ≤ d, with 1 ≤ d ≤ 3; reason: the planning reading asm-dconfig (p. 2); a d-dimensional configuration in ℝ³ is one lying in a d-dimensional affine subspace
--   - encoding: λ_min(S) ≥ c → ⟨v, S v⟩ ≥ c ‖v‖² for every real vector v; reason: S is real symmetric, so the Rayleigh quotient bound is the eigenvalue bound
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, End Matter (lower bound on λmin(S)), pp. 7-8

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic

set_option autoImplicit false

open MeasureTheory

namespace AtomicOrbitalSim

/-- Lower bound on the smallest eigenvalue of the Gram matrix (arXiv:2610.00950v1, End Matter,
pp. 7-8). Let `1 ≤ d ≤ 3`, `L ≥ 1`, `β, ζ, δ > 0`, and let the nuclei `r_1, …, r_n ∈ ℝ³` be in a
`d`-dimensional configuration with `min_{I ≠ J} |r_I − r_J| ≥ δ`. Let `χ_{Ii}` (`I ∈ [n]`, `i ∈ [L]`)
be normalized functions in `L²(ℝ³)` with the decay property (2) around `r_I`, on-site orthogonal
(`⟨χ_{Ii}|χ_{Ij}⟩ = 0` for `i ≠ j`). Then the Gram matrix satisfies
`λ_min(S) ≥ 1 − (16πβ²L/ζ³) d! (12/(δζ))^d e^{−ζδ/4}`, written as `⟨v, S v⟩ ≥ (that number) ‖v‖²`
for every real vector `v`. -/
theorem endmatter_lambda_min_lower_bound (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (L : ℕ) (hL : 1 ≤ L)
    (β ζ δ : ℝ) (hβ : 0 < β) (hζ : 0 < ζ) (hδ : 0 < δ) (n : ℕ) (r : Fin n → E3)
    (hsep : IsSeparated r δ) (hdim : IsDimConfig d r) (χ : Fin n × Fin L → E3 → ℝ)
    (hL2 : ∀ p, MemLp (χ p) 2) (hnorm : ∀ p, ∫ x, χ p x ^ 2 = 1)
    (hdec : ∀ I i, HasDecay (χ (I, i)) (r I) β ζ)
    (honsite : ∀ (I : Fin n) (i j : Fin L), i ≠ j → ∫ x, χ (I, i) x * χ (I, j) x = 0) :
    ∀ v : Fin n × Fin L → ℝ,
      (1 - 16 * Real.pi * β ^ 2 * L / ζ ^ 3 * (Nat.factorial d : ℝ) * (12 / (δ * ζ)) ^ d *
          Real.exp (-ζ * δ / 4)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (gram χ).mulVec v := by sorry

end AtomicOrbitalSim
