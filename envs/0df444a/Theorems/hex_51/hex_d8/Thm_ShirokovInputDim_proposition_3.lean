-- Prove2me | Theorems.hex_51.hex_d8.Thm_ShirokovInputDim_proposition_3
-- name    : ShirokovInputDim.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:41.528053+00:00
-- url     : https://prove2.me/theorems/51d80948-4473-5337-a5e4-bc4bbf6ca61d
-- title:
--   Proposition 3 — continuity bound (21) for the output conditional mutual information, the $\Phi=\Psi$ refinement, tightness and diamond-norm variant
-- statement:
--   Let $\Phi,\Psi:A\to B$ be arbitrary channels and let $C,D$ be any systems (all separable). Let $\rho,\sigma$ be states of $ACD$ whose marginals $\rho_A,\sigma_A$ are supported by a finite-dimensional subspace $H^0_A\subseteq H_A$, and put $d_A=\dim H^0_A$. Put
--   $$\varepsilon=\tfrac12\|\rho-\sigma\|_1+\delta,$$
--   where $\delta$ is either $\beta(\Phi,\Psi)$ or $\|\Phi-\Psi\|_\diamond^{1/2}$. For both choices of $\delta$:
--
--   - **(a)** Both values are finite and
--   $$|I(B:D|C)_{\Phi\otimes\mathrm{Id}_{CD}(\rho)}-I(B:D|C)_{\Psi\otimes\mathrm{Id}_{CD}(\sigma)}|\le2\varepsilon\log d_A+2\varepsilon\log2+2g(\varepsilon).\qquad(21)$$
--   - **(b)** If $\Phi=\Psi$, the summand $2\varepsilon\log2$ can be removed.
--
--   **Tightness.** (21) is tight in both cases (c) $\Phi=\Psi$ and (d) $\rho=\sigma$, even for trivial $C$, where $I(B:D|C)=I(B:D)$: the coefficient 2 of $\varepsilon\log d_A$ cannot be lowered. For every $c<2$ and $\varepsilon_0>0$ there is $d_0$ such that for every $d\ge d_0$ there are data of that case, with trivial $C$, $\delta=\beta(\Phi,\Psi)$, $d_A=d$ and $0<\varepsilon\le\varepsilon_0$, whose left-hand side is at least $c\,\varepsilon\log d$.
--
--   Differences from the source:
--   - encoding: separable (finite- or infinite-dimensional) Hilbert spaces H, states S(H), trace norm, completed tensor products, channels (CPTP maps T(H_A) → T(H_B)) → ℓ²(I) for a countable basis-label type I (product labels for tensor products), coefficient arrays, the published nuclear trace class, states and CPTP channels (Dependency50.P33, Frontier18.P01); reason: every separable Hilbert space has a countable orthonormal basis; the same objects and values; footnote 1's infinite-dimensional systems are included, finite ones as well
--   - generalization: systems A, B, C, D, E, … are assumed infinite-dimensional (footnote 1, p. 6: 'Here and in what follows'), except where the statement itself makes a system finite → every countable basis-label type, finite or infinite (finite-dimensional systems admitted); reason: the statement over all countable label types contains every infinite-dimensional instance, so it specializes to the source's statement; the finite-dimensional instances are true as well (a finite system embeds isometrically into an infinite one, and every quantity in the statement is unchanged by such an embedding)
--   - encoding: β(Φ, Ψ) = inf ‖V_Φ − V_Ψ‖ over common Stinespring representations with an environment E (3) → bures Φ Ψ: infimum in [0, ∞] over every countable environment label type E and every pair of Stinespring isometries into ℓ²(B × E), operator norm; used through toReal; reason: the paper's environments are separable; the infimum is over a nonempty set (Stinespring's theorem) and is ≤ 2, so toReal is the printed number
--   - reading: ‖Φ − Ψ‖⋄ = sup over ρ ∈ T(H_AR), ‖ρ‖₁ = 1, of ‖(Φ − Ψ) ⊗ Id_R(ρ)‖₁ with R unspecified → diamondDist: the same supremum over trace-class X on ℓ²(A × A) with ‖X‖₁ = 1, i.e. R a copy of A; reason: the paper does not fix R; R ≅ A is the standard choice and already attains the diamond norm
--   - encoding: states ρ, σ ∈ S(H_ACD); I(B:D|C) of Φ ⊗ Id_CD(ρ); trivial C → registers A × (D × C), output B × (D × C) with the published qcmi (= (9)); trivial C is the one-point type Unit; reason: a labelling of the tensor factors; a one-dimensional C gives I(B:D|C) = I(B:D)
--   - encoding: ρ_A, σ_A supported by a finite-dimensional H⁰_A → K^⊥ ⊆ ker ρ_A and K^⊥ ⊆ ker σ_A for a finite-dimensional submodule K of ℓ²(A), d_A = finrank K; reason: the same condition
--   - encoding: |ΔI| for [0, ∞]-valued conditional mutual informations → finiteness of both values as conclusions of (a), then the bound on their toReal; reason: finite by the finite-rank output CMI bound (p. 9); the printed difference presupposes it
--   - reading: 'tight' (cases Φ = Ψ and ρ = σ with trivial C, ε as in (21) with δ = β, d = d_A; not defined in the paper, which refers to [15]) → optimality of the coefficient 2 of ε log d: for every c < 2 and ε₀ > 0 there is d₀ such that for every d ≥ d₀ there are admissible data (systems, channels, states, chosen existentially) of the case with dimension parameter d and 0 < ε ≤ ε₀ whose left-hand side is ≥ c ε log d; reason: the planned reading of tightness (BRIEF pitfalls); the paper's witnesses (erasure channels, [15]'s examples) are of this form for large d_A
--   - encoding: log of unspecified base → natural logarithm (Real.log), entropies in nats; reason: every term of every bound scales by the same factor under a change of base
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Proposition 3, p. 10

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_fb.hex_f2.Def_QAlgorithms_Papers_Independent_Frontier18_P08
import Definitions.hex_3d.hex_d2.Def_QAlgorithms_Papers_Independent_Claimed50_P39
import Definitions.hex_19.hex_fb.Def_QAlgorithms_Papers_Independent_Renew46_P08
import Definitions.hex_29.hex_16.Def_ShirokovInputDim_Systems
import Definitions.hex_d3.hex_a6.Def_ShirokovInputDim_Distances

open scoped ENNReal

namespace ShirokovInputDim

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State tensorApply)
open QAlgorithms.Papers.Independent.Frontier18.P01 (Channel)
open QAlgorithms.Papers.Independent.Frontier18.P08 (partialTraceSecond)
open QAlgorithms.Papers.Independent.Claimed50.P39 (g)
open QAlgorithms.Papers.Independent.Renew46.P08 (qcmi extendedHalfTraceDistance)

/-- Proposition 3 (arXiv:1604.00568v1, p. 10). Let `Φ, Ψ : A → B` be arbitrary channels and
`C, D` any systems (all separable). Let `ρ, σ` be states of `ACD` (registers `A × (D × C)`, so that
`I(B:D|C)` is evaluated on `(Φ ⊗ Id_{CD})(ρ)` on `B × (D × C)`) whose marginals `ρ_A, σ_A` are
supported by a finite-dimensional subspace `H⁰_A ⊆ H_A`, `d_A = dim H⁰_A`. Write
`ε = ½‖ρ − σ‖₁ + δ` with `δ = β(Φ, Ψ)` or `δ = ‖Φ − Ψ‖⋄^{1/2}`. Then, for both choices of `δ`:
(a) both values are finite and
    `|I(B:D|C)_{Φ⊗Id_{CD}(ρ)} − I(B:D|C)_{Ψ⊗Id_{CD}(σ)}| ≤ 2ε log d_A + 2ε log 2 + 2g(ε)` (21);
(b) if `Φ = Ψ`, the summand `2ε log 2` can be removed.
(21) is tight (the coefficient 2 of `ε log d_A` cannot be lowered) in both cases (c) `Φ = Ψ` and
(d) `ρ = σ`, even for trivial `C` (a one-point label type, `I(B:D|C) = I(B:D)`): for every
`c < 2` and `ε₀ > 0` there is `d₀` such that for every `d ≥ d₀` there are admissible data of that
case with `d_A = d`, `0 < ε ≤ ε₀` (with `δ = β(Φ, Ψ)`) and left-hand side `≥ c ε log d`. -/
theorem proposition_3 :
    (∀ {A B C D : Type} [Countable A] [Countable B] [Countable C] [Countable D]
      (Φ Ψ : Channel A B) (ρ σ : State (A × (D × C))) (K : Submodule ℂ (Hilbert A))
      [FiniteDimensional ℂ K],
      SupportedIn (partialTraceSecond ρ.coefficients) K →
      SupportedIn (partialTraceSecond σ.coefficients) K →
      ∀ δ ∈ ({(bures Φ Ψ).toReal, Real.sqrt (diamondDist Φ.val Ψ.val).toReal} : Set ℝ),
        let ε := (extendedHalfTraceDistance ρ.coefficients σ.coefficients).toReal + δ
        let d : ℝ := Module.finrank ℂ K
        (qcmi (tensorApply Φ.val ρ.coefficients) < ⊤ ∧
          qcmi (tensorApply Ψ.val σ.coefficients) < ⊤ ∧
          |(qcmi (tensorApply Φ.val ρ.coefficients)).toReal -
              (qcmi (tensorApply Ψ.val σ.coefficients)).toReal| ≤
            2 * ε * Real.log d + 2 * ε * Real.log 2 + 2 * g ε) ∧
        (Φ = Ψ →
          |(qcmi (tensorApply Φ.val ρ.coefficients)).toReal -
              (qcmi (tensorApply Ψ.val σ.coefficients)).toReal| ≤
            2 * ε * Real.log d + 2 * g ε)) ∧
    (∀ c : ℝ, c < 2 → ∀ ε₀ : ℝ, 0 < ε₀ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ (A B D : Type) (_ : Countable A) (_ : Countable B) (_ : Countable D) (Φ : Channel A B)
        (ρ σ : State (A × (D × Unit))) (K : Submodule ℂ (Hilbert A)),
        Module.finrank ℂ K = d ∧ SupportedIn (partialTraceSecond ρ.coefficients) K ∧
        SupportedIn (partialTraceSecond σ.coefficients) K ∧
        0 < (extendedHalfTraceDistance ρ.coefficients σ.coefficients).toReal +
          (bures Φ Φ).toReal ∧
        (extendedHalfTraceDistance ρ.coefficients σ.coefficients).toReal +
          (bures Φ Φ).toReal ≤ ε₀ ∧
        c * ((extendedHalfTraceDistance ρ.coefficients σ.coefficients).toReal +
            (bures Φ Φ).toReal) * Real.log d ≤
          |(qcmi (tensorApply Φ.val ρ.coefficients)).toReal -
              (qcmi (tensorApply Φ.val σ.coefficients)).toReal|) ∧
    (∀ c : ℝ, c < 2 → ∀ ε₀ : ℝ, 0 < ε₀ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ (A B D : Type) (_ : Countable A) (_ : Countable B) (_ : Countable D)
        (Φ Ψ : Channel A B) (ρ : State (A × (D × Unit))) (K : Submodule ℂ (Hilbert A)),
        Module.finrank ℂ K = d ∧ SupportedIn (partialTraceSecond ρ.coefficients) K ∧
        0 < (extendedHalfTraceDistance ρ.coefficients ρ.coefficients).toReal +
          (bures Φ Ψ).toReal ∧
        (extendedHalfTraceDistance ρ.coefficients ρ.coefficients).toReal +
          (bures Φ Ψ).toReal ≤ ε₀ ∧
        c * ((extendedHalfTraceDistance ρ.coefficients ρ.coefficients).toReal +
            (bures Φ Ψ).toReal) * Real.log d ≤
          |(qcmi (tensorApply Φ.val ρ.coefficients)).toReal -
              (qcmi (tensorApply Ψ.val ρ.coefficients)).toReal|) := by sorry

end ShirokovInputDim
