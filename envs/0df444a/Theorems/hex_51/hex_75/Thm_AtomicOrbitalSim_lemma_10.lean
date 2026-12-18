-- Prove2me | Theorems.hex_51.hex_75.Thm_AtomicOrbitalSim_lemma_10
-- name    : AtomicOrbitalSim.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:13.519139+00:00
-- url     : https://prove2.me/theorems/51751baa-8c70-5e31-ace1-f6ad9db6b993
-- title:
--   Lemma 10: $|h_{pq}|\le c_1e^{-\frac\zeta2|r_P-r_Q|}g_d(n)$ and $|h_{pqrs}|\le c_2\min(1,|r_I-r_J|^{-1})e^{-\frac\zeta2(|r_P-r_Q|+|r_R-r_S|)}$ (corrected: $n\ge2$ for $d=1$)
-- statement:
--   Fix $1\le d\le3$, $L\ge1$, $\beta,\zeta,\delta>0$ and $Z_{\max}$. There are $c_1,c_2>0$ independent of $n$ such that the following holds for every $n$, all nuclei $r_1,\dots,r_n\in\mathbb R^3$ in a $d$-dimensional configuration with $\min_{I\ne J}|r_I-r_J|\ge\delta$, all charges $Z\in[Z_{\max}]^n$, and every family of normalized $\chi_{Ii}\in L^2(\mathbb R^3)$ with the decay property (2) around $r_I$. Let $h_{pq},h_{pqrs}$ be the coefficients of Eq. (1) of the orbitals $\chi_p$, where $p=(P,i)$ sits at nucleus $P$. Then for all $p,q,r,s$ (the bound on $h_{pq}$ for $n\ge2$ when $d=1$; the bound on $h_{pqrs}$ for every $n$):
--   $$|h_{pq}|\le c_1e^{-\frac\zeta2|r_P-r_Q|}\cdot\begin{cases}\log n,&d=1\\ n^{\frac{d-1}{d}},&d>1\end{cases}\qquad|h_{pqrs}|\le c_2\min(1,|r_I-r_J|^{-1})\,e^{-\frac\zeta2(|r_P-r_Q|+|r_R-r_S|)},$$
--   with $I\in\{P,Q\}$, $J\in\{R,S\}$ maximizing $|r_I-r_J|$.
--
--   Differences from the source:
--   - correction: the one-electron bound for every n → for n ≥ 2 when d = 1 (hypothesis d = 1 → 2 ≤ n on the one-electron clause only; the two-electron bound keeps every n); reason: for d = 1 and n = 1 the printed factor log n is 0, but h_pp ≠ 0 in general: a normalized 1s orbital e^{−|r|}/√π with Z = 1 has h_11 = ½ − 1 − 5/16 ≠ 0 (DISPROOF.md); the excluded case is d = 1, n = 1 only, and the proof bounds Σ_{I≠P} 1/|r_P − r_I| by Lemma 9 (13), which is O(1) there
--   - generalization: an atomic-orbital set (Definition 1, which includes λ_min(S) ≥ A) → normalized functions in L²(ℝ³) with the decay property (2) around their nucleus; no λ_min hypothesis; reason: the proof never uses λ_min(S) ≥ A; every atomic-orbital set satisfies the hypotheses
--   - reading: nuclei 'arranged in a d-dimensional configuration' (never defined in the paper) → IsDimConfig d r: the affine span of r_1, …, r_n has dimension ≤ d, with 1 ≤ d ≤ 3; reason: the planning reading asm-dconfig (p. 2); a d-dimensional configuration in ℝ³ is one lying in a d-dimensional affine subspace
--   - reading: kinetic part ∫ ϕ_p (−∇²/2) ϕ_q of h_pq in Eq. (1) → the weak form ½ ∫ ∇ϕ_p · ∇ϕ_q; reason: Definition 1 provides only first derivatives; the proof of Lemma 10 (p. 10) bounds exactly this form, which equals the strong form by integration by parts for twice-differentiable decaying orbitals
--   - reading: the coefficients of Eq. (1), defined for orthonormal orbitals ϕ_p → oneElectron / twoElectron evaluated at the orbitals χ_p of the given family; reason: the lemma speaks of 'the 1- and 2-electron coefficients of an atomic orbital set'
--   - encoding: charges Z ∈ [Z_max]^n with Z_max a constant (p. 3) → Z : Fin n → ℕ with 1 ≤ Z_I ≤ Z_max, Z_max bound before the constants; reason: same set of charge vectors
--   - encoding: min(1, |r_I − r_J|^{−1}) → 1 / max 1 D with D = maxPairDist r P Q R S; reason: equal for D > 0, and at D = 0 both are 1 (Lean's 0⁻¹ = 0 would otherwise give 0)
--   - encoding: c₁, c₂ > 0 independent of n → ∃ c₁ c₂ after (d, L, β, ζ, δ, Z_max) and before n, the configuration, the charges and the orbitals; reason: the asymptotic regime of p. 3: one constant for all n and configurations
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, Lemma 10, p. 9

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
import Definitions.hex_fa.hex_7f.Def_AtomicOrbitalSim_Coefficients

set_option autoImplicit false

open MeasureTheory

namespace AtomicOrbitalSim

/-- Lemma 10 (arXiv:2610.00950v1, p. 9), corrected: for `d = 1` the one-electron bound is stated for
`n ≥ 2` (at `n = 1` the printed factor `log n` vanishes). Fix `1 ≤ d ≤ 3`, `L ≥ 1`, `β, ζ, δ > 0` and
`Z_max`. There are `c₁, c₂ > 0` (independent of `n`) such that for every `n`,
all nuclei `r_1, …, r_n ∈ ℝ³` in a `d`-dimensional configuration with `min_{I ≠ J} |r_I − r_J| ≥ δ`,
all charges `Z ∈ [Z_max]^n`, and every family of normalized `χ_{Ii} ∈ L²(ℝ³)` with the decay
property (2) around `r_I`, the coefficients `h_pq`, `h_pqrs` of Eq. (1) of the orbitals `χ_p`
(`p = (P, i)` sits at nucleus `P`) satisfy
`|h_pq| ≤ c₁ e^{−(ζ/2)|r_P − r_Q|} · g_d(n)` (`g_d(n) = log n` if `d = 1`, `n^{(d−1)/d}` if `d > 1`;
this clause for `n ≥ 2` when `d = 1`) and, for every `n`,
`|h_pqrs| ≤ c₂ min(1, |r_I − r_J|^{−1}) e^{−(ζ/2)(|r_P − r_Q| + |r_R − r_S|)}` with `I ∈ {P, Q}`,
`J ∈ {R, S}` maximizing `|r_I − r_J|`; `min(1, D^{−1})` is written `1 / max 1 D`. -/
theorem lemma_10 (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (L : ℕ) (hL : 1 ≤ L) (β ζ δ : ℝ)
    (hβ : 0 < β) (hζ : 0 < ζ) (hδ : 0 < δ) (Zmax : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n : ℕ) (r : Fin n → E3) (Z : Fin n → ℕ) (χ : Fin n × Fin L → E3 → ℝ),
        IsSeparated r δ → IsDimConfig d r →
        (∀ I, 1 ≤ Z I ∧ Z I ≤ Zmax) →
        (∀ p, MemLp (χ p) 2) → (∀ p, ∫ x, χ p x ^ 2 = 1) →
        (∀ I i, HasDecay (χ (I, i)) (r I) β ζ) →
        (∀ p q : Fin n × Fin L, (d = 1 → 2 ≤ n) →
          |oneElectron r Z χ p q| ≤
            c₁ * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) * gd d n) ∧
        (∀ p q s t : Fin n × Fin L,
          |twoElectron χ p q s t| ≤
            c₂ * (1 / max 1 (maxPairDist r p.1 q.1 s.1 t.1)) *
              Real.exp (-(ζ / 2) * (‖r p.1 - r q.1‖ + ‖r s.1 - r t.1‖))) := by sorry

end AtomicOrbitalSim
