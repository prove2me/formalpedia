-- Prove2me | Theorems.hex_8c.hex_77.Thm_FullyConnectedAreaLaw_proposition_2
-- name    : FullyConnectedAreaLaw.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:26:58.940506+00:00
-- url     : https://prove2.me/theorems/8c77b845-7e95-5bfb-bb2e-7220356ef5da
-- title:
--   Proposition 2 — (S.98) ⇒ ‖Π_{>z}Ω‖ ≤ (1+4C_z̃)/⟨Ω|Π_{≤z̃}|Ω⟩ · e^{−2m/ξ_m}
-- statement:
--   Standing model: $n$ qudits on $\Lambda=\{1,\dots,n\}$ of local dimension $d<n$; $H=\sum_{Z\subseteq\Lambda}h_Z$ with every $h_Z$ Hermitian, supported on $Z$ and $h_Z=0$ for $|Z|>k$; $\|h_{\{i\}}\|\le g_0$ for every $i$ and $\sum_{Z\ni i,i'}\|h_Z\|\le g_1/n$ for every $i\ne i'$ (S.5); $\bar g=g_0+g_1$; $\Omega$ a unit vector with $H\Omega=E_0\Omega$ and $\langle\psi,(H-E_0)\psi\rangle\ge\Delta\|\psi\|^2$ for all $\psi\perp\Omega$, $\Delta>0$; $\gamma=6k^2$; norms of operators are operator norms, logarithms natural. Here the paper's normalization $H|\Omega\rangle=0$ ($E_0=0$, Eq. (S.7)) is kept.
--
--   Let $|0\rangle_i$ be any unit vectors defining $M=\sum_iQ_i$, $\Pi_{\le z}$, $\Pi_{>z}$. Given $E^*\in\mathbb R$, $\tilde z$ and $\eta$ with
--   $$\|\Pi_{\le z}(H-E^*)\Pi_{\le z}\|\le\eta z\quad\text{for every real }z\ge\tilde z\qquad(S.98)$$
--   and $\langle\Omega|\Pi_{\le\tilde z}|\Omega\rangle>0$: for every $z\in\mathbb N$ with $z\ge\tilde z$,
--   $$\|\Pi_{>z}|\Omega\rangle\|\le\frac{1+4C_{\tilde z}}{\langle\Omega|\Pi_{\le\tilde z}|\Omega\rangle}e^{-2m/\xi_m},\quad m=\left\lfloor\frac{z-\tilde z}{k}\right\rfloor,\ \xi_m=\left(1+\frac{4m}{\beta_0\Delta}\right)^{1/2},\ \beta_0=\frac1{4e\eta k},\ C_{\tilde z}=2e^{\tilde z/k}.$$
--
--   Differences from the source:
--   - generalization: Δ is the spectral gap of the nondegenerate ground state → Δ > 0 is any lower bound on the gap: ⟨ψ,(H−E₀)ψ⟩ ≥ Δ‖ψ‖² for all ψ ⊥ Ω; reason: the proofs use only (H−E₀)(1−Π_Ω) ≥ Δ(1−Π_Ω) (Eq. (S.48)); taking Δ equal to the gap gives the paper's statement
--   - reading: Σ_{Z∋i,i'} ‖h_Z‖ ≤ g₁/n for all i, i' ∈ Λ (S.5) → for all i ≠ i'; reason: at i = i' the bound would read Σ_{Z∋i}‖h_Z‖ ≤ g₁/n, contradicting the derivation of (S.6), which sums the pair bound over i' ∈ i^c
--   - encoding: unique (nondegenerate) ground state |Ω⟩ → unit vector Ω with HΩ = E₀Ω and the gap inequality on Ω^⊥ (IsGappedGroundState); reason: with Δ > 0 this is exactly nondegeneracy of the lowest eigenvalue together with the gap bound; no instance changes
--   - generalization: P_i, Q_i, M built from the mean-field vectors |0⟩_i → any unit reference vectors e_i; reason: the proof uses only that M = Σ_i Q_i for site projectors and that a k-local H changes M by at most k; the mean-field vectors are an instance
--   - reading: (S.98) 'for z ≥ z̃' with z̃ given (z̃ is real in Theorem 2) → (S.98) for every real z ≥ z̃; reason: the proof applies (S.98) at the real thresholds z̃ + km (S.110)-(S.111)
--   - encoding: the fraction with denominator ⟨Ω|Π_{≤z̃}|Ω⟩ → hypothesis 0 < Re⟨Ω|Π_{≤z̃}|Ω⟩; reason: the printed bound is undefined when the denominator is 0; this excludes only that case
--   - encoding: m = ⌊(z − z̃)/k⌋ → Nat.floor ((z − z̃)/k); reason: z ≥ z̃ makes the argument nonnegative, where Nat.floor is the floor
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Proposition 2, SI p. 11 (PDF 22)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_0e.hex_b6.Def_FullyConnectedAreaLaw_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Proposition 2** (polynomial filtering). arXiv:2411.02140v3, Proposition 2, SI p. 11
(PDF 22).

Standing model as in Lemma 2, with the paper's normalization `H|Ω⟩ = 0` (Eq. (S.7)): `Ω` is a
nondegenerate ground state of `H` with energy `0` and gap at least `Δ > 0`. Let `e_i` be any
unit reference vectors defining `M = Σ_i Q_i` and `Π_{≤z}`, `Π_{>z}`. Given `E* ∈ ℝ`, `z̃` and
`η` with `‖Π_{≤z}(H − E*)Π_{≤z}‖ ≤ ηz` for all `z ≥ z̃` (S.98), and `⟨Ω|Π_{≤z̃}|Ω⟩ > 0`: for every
`z ∈ ℕ` with `z ≥ z̃`,
`‖Π_{>z}|Ω⟩‖ ≤ (1 + 4C_z̃)/⟨Ω|Π_{≤z̃}|Ω⟩ · e^{−2m/ξ_m}`, `m = ⌊(z − z̃)/k⌋`,
`ξ_m = (1 + 4m/(β₀Δ))^{1/2}`, `β₀ = 1/(4eηk)`, `C_z̃ = 2e^{z̃/k}`. -/
theorem proposition_2 {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω 0 Δ)
    (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1)
    (Estar zt η : ℝ)
    (hS98 : ∀ z : ℝ, zt ≤ z →
      opNorm (piLe e z * (ham h - (Estar : ℂ) • (1 : Op n d)) * piLe e z) ≤ η * z)
    (hpos : 0 < (expect (piLe e zt) Ω).re) :
    ∀ z : ℕ, zt ≤ z →
      vnorm (piGt e z *ᵥ Ω) ≤
        (1 + 4 * (2 * Real.exp (zt / k))) / (expect (piLe e zt) Ω).re *
          Real.exp (-(2 * (⌊((z : ℝ) - zt) / k⌋₊ : ℝ)) /
            Real.sqrt (1 + 4 * (⌊((z : ℝ) - zt) / k⌋₊ : ℝ) /
              ((1 / (4 * Real.exp 1 * η * k)) * Δ))) := by sorry

end FullyConnectedAreaLaw
