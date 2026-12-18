-- Prove2me | Theorems.hex_af.hex_d3.Thm_DeFinettiAnyDist_corollary_2
-- name    : DeFinettiAnyDist.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:14.709186+00:00
-- url     : https://prove2.me/theorems/afd3b182-efe9-5e6a-87d2-288d3a97cd2e
-- title:
--   Corollary 2 — de Finetti theorems in any distance, norm, Rényi and smoothed divergence (corrected: purified-distance smoothing gives $\log(1-\varepsilon^2)$)
-- statement:
--   **Corollary 2 (de Finetti theorems in other distances).** Assume the setting of Theorem 4: $|\Psi^{(n)}\rangle\in\operatorname{Sym}^n(\mathcal H)$ is a symmetric pure state, $\dim\mathcal H=D\ge1$, and $0\le r\le k\le n$. Let $(\mu_{nkr},\omega^{(k,r)}_\phi)$ be any representation as in Theorem 4: $\mu_{nkr}$ is a probability measure on pure states, each $\omega^{(k,r)}_\phi$ is $\binom kr$-almost-iid along $|\phi\rangle$, and $(1-\varepsilon_{nkr})\Psi^{(k)}\le\int\omega^{(k,r)}_\phi d\mu_{nkr}$. Let $\mu_n$ be the measure of Corollary 1. Consider both pairs
--
--   * $Y=\int\omega^{(k,r)}_\phi\,d\mu_{nkr}(\phi)$ with $\lambda=1-(n-k+1)^{D-1}\exp(-(n-k)(r+1)/n)$ (56), and
--   * $Y=\int|\phi\rangle\langle\phi|^{\otimes k}d\mu_n(\phi)$ with $\lambda=1-Dk/n$ (57).
--
--   For each pair:
--
--   * Let $d(\rho,\sigma)$ be any distance measure such that $\sigma\ge\lambda'\rho$ implies $d(\rho,\sigma)\le f(\lambda')$ for a function $f$. Then $d(\Psi^{(k)},Y)\le f(\lambda)$.
--   * **Item 1.** For any norm $\|\cdot\|$, $\|\Psi^{(k)}-Y\|\le(1-\lambda)\sup_{\rho,\sigma\in\mathcal D(\mathcal H^{\otimes k})}\|\rho-\sigma\|$. For a Schatten norm, $p\in[1,\infty]$, $\|\Psi^{(k)}-Y\|_p\le2^{1/p}(1-\lambda)$.
--   * **Item 2.** If $\lambda>0$: for any divergence $\mathbb D$ that is anti-monotone in the second argument ($\sigma_1\le\sigma_2\Rightarrow\mathbb D(\rho\|\sigma_1)\ge\mathbb D(\rho\|\sigma_2)$) and satisfies $\mathbb D(\rho\|\lambda'\rho)=-\log\lambda'$, $\mathbb D(\Psi^{(k)}\|Y)\le-\log\lambda$.
--   * **Item 3.** If $\lambda>0$ and $0\le\varepsilon<1$:
--     * $D^\varepsilon_{\max}(\Psi^{(k)}\|Y)\le-\log\lambda+\log(1-\varepsilon)$ with smoothing in generalized trace distance;
--     * $D^\varepsilon_{\max}(\Psi^{(k)}\|Y)\le-\log\lambda+\log(1-\varepsilon^2)$ with smoothing in purified distance (**corrected**; the paper prints $\log(1-\varepsilon)$);
--     * $D^\varepsilon_H(\Psi^{(k)}\|Y)\le-\log\lambda-\log(1-\varepsilon)$.
--
--   Logarithms are natural.
--
--   Differences from the source:
--   - correction: item 3, D^ε_max smoothed in purified distance: f(λ) = −log λ + log(1 − ε) → f(λ) = −log λ + log(1 − ε²); reason: false as printed: any ρ̃ within purified distance ε of a normalized ρ has Tr ρ̃ ≥ F_*(ρ̃, ρ) ≥ 1 − ε², so D^ε_max(ρ‖σ) ≥ log(1 − ε²) for every normalized σ; (57) at k = 0 (Ψ^(0) = 1, ∫φ^⊗0 dμ_n = 1, λ = 1) would give log(1 − ε) < log(1 − ε²) for 0 < ε < 1. The proof (p. 19) names ρ̃ = λρ as the feasible point, a typo for ρ̃ = (1 − ε)ρ, which is feasible in generalized trace distance but lies at purified distance √ε > ε; ρ̃ = (1 − ε²)ρ is feasible in purified distance and gives the corrected bound, which is attained at k = 0. See DISPROOF.md
--   - encoding: f(λ) = −log λ in items 2-3 and log(1 − ε) in item 3 → premises λ > 0 (i.e. bound < 1) and 0 ≤ ε < 1 on those clauses; reason: nondegeneracy: −log λ and log(1 − ε) are undefined for λ ≤ 0 or ε ≥ 1, where the printed bound has no meaning
--   - generalization: 'under the assumptions of Theorem 4' with its μ_nkr, ω_φ → for every (μ, ω) satisfying the conclusion (40) of Theorem 4; reason: the representation constructed in Theorem 4 is one such pair, so the statement specializes to the paper's
--   - generalization: any norm ‖·‖ (item 1) → any function satisfying the triangle inequality and ‖cX‖ = |c|‖X‖ for real c (a real seminorm); reason: every norm on the matrix space is such a function; the proof uses only these two properties
--   - generalization: divergence anti-monotone in the second argument for all σ₁ ≤ σ₂ → anti-monotonicity assumed only for positive semidefinite σ₁ ≤ σ₂ and states ρ; reason: a weaker hypothesis; λρ and Y are positive semidefinite, which is all the proof uses
--   - encoding: real-valued distance d, function f and divergences → values in the extended reals `EReal`; reason: real-valued measures embed; Rényi divergences can take the value +∞
--   - encoding: 'σ ≥ λρ implies d(ρ, σ) ≤ f(λ)' → for all states ρ, σ and all real λ with σ − λρ positive semidefinite; reason: d is a distance measure on states (pp. 18-19)
--   - encoding: D^ε_max, D^ε_H, trace distance and purified distance 'see e.g. [64]' → `DmaxSmoothTD`, `DmaxSmoothPD`, `DH` with the generalized trace distance and the purified distance of [64], smoothing over subnormalized states, natural logarithm; reason: the paper defers the definitions to [64]
--   - encoding: Tr_{n−k} traces out n − k of the n systems → `ptraceLast` traces out the last n − k sites; reason: the paper fixes positions k+1, …, n in (58)-(59); under permutation invariance the choice does not matter
--   - encoding: the normalized Haar (unitarily invariant) measure dφ on pure states / dU on U(·) → any probability measure with the invariance property (`IsUniformPure`, `IsHaarUnitary`); reason: these invariant probability measures exist and are unique, so quantifying over them is the same as using the Haar measure
--   - encoding: a probability measure on the set of pure states of ℋ → a probability measure on ℂ^D concentrated on unit vectors (`IsPureStateMeasure`); reason: a pure state is represented by a unit vector; every integrand depends only on |φ⟩⟨φ|
--   - encoding: operator-valued integrals ∫ X dμ (Bochner) → entrywise integrals `matInt` together with entrywise integrability `MatIntegrable` in the conclusion; reason: in a finite-dimensional matrix space the Bochner integral is computed entrywise; asserting integrability excludes the junk value 0 of a non-integrable integral
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Corollary 2, p. 18

import Mathlib
import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_7c.hex_96.Def_DeFinettiAnyDist_PureSetting
import Definitions.hex_b3.hex_80.Def_DeFinettiAnyDist_Divergences

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder ENNReal

namespace DeFinettiAnyDist

/-- **Corollary 2** (de Finetti theorems in other distances; arXiv:2609.40343v1, Corollary 2,
pp. 18-19), with the purified-distance clause of item 3 **corrected**.

Setting of Theorem 4: `|Ψ^{(n)}⟩ ∈ Sym^n(ℋ)` symmetric pure, `dim ℋ = D ≥ 1`, `0 ≤ r ≤ k ≤ n`.
`(μ, ω)` is any representation as in Theorem 4 (`μ` a probability measure on pure states, `ω_φ`
`(k r)`-almost-iid along `|φ⟩`, `(1 - ε_{nkr}) Ψ^{(k)} ≤ ∫ ω_φ dμ`), and `μ_n` is the measure of
Corollary 1. For both pairs `(Y, λ) = (∫ ω_φ dμ, 1 - (n-k+1)^{D-1} e^{-(n-k)(r+1)/n})` (Eq. (56)) and
`(Y, λ) = (∫ |φ⟩⟨φ|^{⊗k} dμ_n, 1 - Dk/n)` (Eq. (57)):
* for every `d` and `f` such that `σ ≥ λ'ρ` implies `d(ρ, σ) ≤ f(λ')` (for states `ρ, σ`),
  `d(Ψ^{(k)}, Y) ≤ f(λ)`;
* item 1: for every norm (here: every real seminorm) `‖·‖`,
  `‖Ψ^{(k)} - Y‖ ≤ (1 - λ) sup_{ρ,σ ∈ 𝒟(ℋ^{⊗k})} ‖ρ - σ‖`, and for Schatten norms `p ∈ [1, ∞]`,
  `‖Ψ^{(k)} - Y‖_p ≤ 2^{1/p}(1 - λ)`;
* if `λ > 0`: item 2: `𝔻(Ψ^{(k)}‖Y) ≤ -log λ` for every divergence `𝔻` that is anti-monotone in the
  second argument and satisfies `𝔻(ρ‖λ'ρ) = -log λ'`;
* if `λ > 0` and `0 ≤ ε < 1`: item 3: `D^ε_max(Ψ^{(k)}‖Y) ≤ -log λ + log(1 - ε)` with smoothing in
  generalized trace distance; `D^ε_max(Ψ^{(k)}‖Y) ≤ -log λ + log(1 - ε²)` with smoothing in purified
  distance (**corrected**: printed `log(1 - ε)`, false); `D^ε_H(Ψ^{(k)}‖Y) ≤ -log λ - log(1 - ε)`. -/
theorem corollary_2 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (n k r : ℕ) (hrk : r ≤ k) (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) (hΨ : IsUnitVec Ψ)
    (hsym : IsSymVec Ψ) (μφ : Measure (α → ℂ)) (hμφ : IsUniformPure μφ)
    (μ : Measure (α → ℂ)) (ω : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ)
    (hμ : IsPureStateMeasure μ) (hω : ∀ φ, IsUnitVec φ → IsAlmostIID k r (proj φ) (ω φ))
    (hωint : MatIntegrable μ ω)
    (hrep : (matInt μ ω -
      ((1 - epsPure (Fintype.card α) n k r : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)).PosSemidef) :
    ∀ (Y : Matrix (Fin k → α) (Fin k → α) ℂ) (lam : ℝ),
      (Y = matInt μ ω ∧ lam = 1 - expBound (Fintype.card α) n k r) ∨
        (Y = matInt (corMeasure μφ n (proj Ψ)) (fun φ => tpow k (proj φ)) ∧
          lam = 1 - (Fintype.card α : ℝ) * k / n) →
      -- general distance measure
      (∀ (dist : Matrix (Fin k → α) (Fin k → α) ℂ → Matrix (Fin k → α) (Fin k → α) ℂ → EReal)
          (f : ℝ → EReal),
          (∀ (ρ σ : Matrix (Fin k → α) (Fin k → α) ℂ) (l : ℝ), IsState ρ → IsState σ →
            (σ - (l : ℂ) • ρ).PosSemidef → dist ρ σ ≤ f l) →
          dist (ptraceLast hkn (proj Ψ)) Y ≤ f lam) ∧
      -- item 1: norms
      (∀ nrm : Matrix (Fin k → α) (Fin k → α) ℂ → ℝ,
          (∀ X Z, nrm (X + Z) ≤ nrm X + nrm Z) → (∀ (c : ℝ) X, nrm ((c : ℂ) • X) = |c| * nrm X) →
          nrm (ptraceLast hkn (proj Ψ) - Y) ≤
            (1 - lam) * ⨆ (ρ : State (Fin k → α)) (σ : State (Fin k → α)), nrm (ρ.1 - σ.1)) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p →
          WHMultiplicativity.schattenNorm p (ptraceLast hkn (proj Ψ) - Y) ≤
            (2 : ℝ) ^ (1 / p).toReal * (1 - lam)) ∧
      -- item 2: anti-monotone divergences with the scaling property
      (0 < lam →
        ∀ Dv : Matrix (Fin k → α) (Fin k → α) ℂ → Matrix (Fin k → α) (Fin k → α) ℂ → EReal,
          (∀ ρ σ₁ σ₂, IsState ρ → σ₁.PosSemidef → (σ₂ - σ₁).PosSemidef → Dv ρ σ₂ ≤ Dv ρ σ₁) →
          (∀ ρ (l : ℝ), IsState ρ → 0 < l → Dv ρ ((l : ℂ) • ρ) = ((-Real.log l : ℝ) : EReal)) →
          Dv (ptraceLast hkn (proj Ψ)) Y ≤ ((-Real.log lam : ℝ) : EReal)) ∧
      -- item 3: smoothed max-divergence and hypothesis-testing divergence
      (0 < lam → ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
          DmaxSmoothTD ε (ptraceLast hkn (proj Ψ)) Y ≤
              ((-Real.log lam + Real.log (1 - ε) : ℝ) : EReal) ∧
          DmaxSmoothPD ε (ptraceLast hkn (proj Ψ)) Y ≤
              ((-Real.log lam + Real.log (1 - ε ^ 2) : ℝ) : EReal) ∧
          DH ε (ptraceLast hkn (proj Ψ)) Y ≤
              ((-Real.log lam - Real.log (1 - ε) : ℝ) : EReal)) := by sorry

end DeFinettiAnyDist
