-- Prove2me | Theorems.hex_c7.hex_ae.Thm_ShirokovInputDim_proposition_1
-- name    : ShirokovInputDim.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:40.36651+00:00
-- url     : https://prove2.me/theorems/c7ae9a56-b390-5ee6-aca5-7d799115da27
-- title:
--   Proposition 1 — Alicki–Fannes–Winter-type bound (16) for $I(A:B|C)$ through an extension with finite-rank $AE$ marginal, finiteness and both refinements
-- statement:
--   Let $A,B,C,E$ be separable systems. Let $\hat\rho,\hat\sigma$ be states of $ABCE$, extensions of $\rho=\operatorname{Tr}_E\hat\rho$ and $\sigma=\operatorname{Tr}_E\hat\sigma$. Suppose $\hat\rho_{AE}$ and $\hat\sigma_{AE}$ have finite rank, i.e. they are supported by a finite-dimensional subspace $K$ of $H_{AE}$. Put $d=\dim K$; for the least such $K$, $d=\dim(\operatorname{supp}\hat\rho_{AE}\vee\operatorname{supp}\hat\sigma_{AE})$. Let $\varepsilon=\tfrac12\|\hat\rho-\hat\sigma\|_1$ and $g(\varepsilon)=(1+\varepsilon)\log(1+\varepsilon)-\varepsilon\log\varepsilon$. Then:
--
--   1. $I(A:B|C)_\rho$ and $I(A:B|C)_\sigma$ are finite.
--   2. They satisfy
--   $$|I(A:B|C)_\rho-I(A:B|C)_\sigma|\le2\varepsilon\log d+2g(\varepsilon).\qquad(16)$$
--   3. If $\hat\rho=\sum_ip_i\hat\rho_i^{AE}\otimes|i\rangle\langle i|_{BC}$ and $\hat\sigma=\sum_iq_i\hat\sigma_i^{AE}\otimes|i\rangle\langle i|_{BC}$ are qc-states with respect to $(AE)(BC)$ for one orthonormal family $\{|i\rangle\}$ of $H_{BC}$, the factor 2 in the first term can be removed:
--   $$|I(A:B|C)_\rho-I(A:B|C)_\sigma|\le\varepsilon\log d+2g(\varepsilon).$$
--   4. Let $\tau_\pm=[\hat\sigma-\hat\rho]_\pm/\operatorname{Tr}[\hat\sigma-\hat\rho]_\pm$, so that $\tau_\pm$ are states with orthogonal supports and $\hat\sigma-\hat\rho=\varepsilon(\tau_+-\tau_-)$. If $\omega\mapsto I(A:B|C)_\omega$ is concave or convex on the convex hull of $\rho,\sigma,\operatorname{Tr}_E\tau_+,\operatorname{Tr}_E\tau_-$, the factor 2 in the second term can be removed:
--   $$|I(A:B|C)_\rho-I(A:B|C)_\sigma|\le2\varepsilon\log d+g(\varepsilon).$$
--
--   Differences from the source:
--   - encoding: separable (finite- or infinite-dimensional) Hilbert spaces H, states S(H), trace norm, completed tensor products, channels (CPTP maps T(H_A) → T(H_B)) → ℓ²(I) for a countable basis-label type I (product labels for tensor products), coefficient arrays, the published nuclear trace class, states and CPTP channels (Dependency50.P33, Frontier18.P01); reason: every separable Hilbert space has a countable orthonormal basis; the same objects and values; footnote 1's infinite-dimensional systems are included, finite ones as well
--   - generalization: systems A, B, C, D, E, … are assumed infinite-dimensional (footnote 1, p. 6: 'Here and in what follows'), except where the statement itself makes a system finite → every countable basis-label type, finite or infinite (finite-dimensional systems admitted); reason: the statement over all countable label types contains every infinite-dimensional instance, so it specializes to the source's statement; the finite-dimensional instances are true as well (a finite system embeds isometrically into an infinite one, and every quantity in the statement is unchanged by such an embedding)
--   - encoding: ρ̂_AE, σ̂_AE of finite rank, d = dim(supp ρ̂_AE ∨ supp σ̂_AE) → for every finite-dimensional submodule K of ℓ²(A × E) supporting both ρ̂_AE and σ̂_AE, the conclusions with d = finrank K; reason: finite rank of both is equivalent to the existence of such K; the least K is the join of the supports, and the bounds increase in d, so the statement for every K is equivalent to the printed one
--   - encoding: states of H_ABCE; I(A:B|C) of ρ = Tr_E ρ̂ → registers (A × (B × C)) × E; ρ = partialTraceSecond ρ̂ on A × (B × C) with the published qcmi (= (9)); reason: a labelling of the factors
--   - reading: ρ̂, σ̂ 'qc-states with respect to the decomposition (AE)(BC)' → ρ̂ = qcExtension e b, σ̂ = qcExtension f b: Σᵢ pᵢ ρ̂ᵢ^{AE} ⊗ |bᵢ⟩⟨bᵢ| with one family b orthonormal on the labels carrying weight in either ensemble; reason: the proof needs τ± to be qc-states too, which holds when ρ̂, σ̂ share the family {|i⟩} (as in the proof of Proposition 2); zero-weight labels are padding
--   - encoding: τ± = [σ̂ − ρ̂]±/Tr[σ̂ − ρ̂]± (Jordan decomposition) → every pair of states τp, τm with τp τm = 0 and σ̂ − ρ̂ = ε(τp − τm); reason: the Jordan decomposition is the unique splitting into positive parts with orthogonal supports, and Tr[σ̂ − ρ̂]₊ = Tr[σ̂ − ρ̂]₋ = ε; when ρ̂ = σ̂ the conclusion is trivial
--   - encoding: ω ↦ I(A:B|C)_ω concave or convex on the convex hull → ConcaveOn ℝ or ConvexOn ℝ of ω ↦ (qcmi ω).toReal on convexHull ℝ of the four coefficient arrays; reason: I(A:B|C) is finite on that hull (bound (18): every element is Tr_E of a state whose AE marginal is supported by K), so the real function is the paper's
--   - encoding: |I_ρ − I_σ| for [0, ∞]-valued conditional mutual informations → finiteness (clause 1) and bounds on toReal; reason: the paper's finiteness clause; the same numbers
--   - encoding: log of unspecified base → natural logarithm (Real.log), entropies in nats; reason: every term of every bound scales by the same factor under a change of base
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Proposition 1, p. 6

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_fb.hex_f2.Def_QAlgorithms_Papers_Independent_Frontier18_P08
import Definitions.hex_3d.hex_d2.Def_QAlgorithms_Papers_Independent_Claimed50_P39
import Definitions.hex_19.hex_fb.Def_QAlgorithms_Papers_Independent_Renew46_P08
import Definitions.hex_29.hex_16.Def_ShirokovInputDim_Systems

open scoped ENNReal

namespace ShirokovInputDim

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Frontier18.P01 (CountableStateEnsemble)
open QAlgorithms.Papers.Independent.Frontier18.P08 (partialTraceSecond)
open QAlgorithms.Papers.Independent.Claimed50.P39 (g)
open QAlgorithms.Papers.Independent.Renew46.P08 (qcmi extendedHalfTraceDistance)

/-- Proposition 1 (arXiv:1604.00568v1, p. 6). Let `A, B, C, E` be separable systems and let
`ρ̂, σ̂` be states of `ABCE` (registers `(A × (B × C)) × E`), extensions of `ρ = Tr_E ρ̂` and
`σ = Tr_E σ̂`. Suppose `ρ̂_{AE}` and `σ̂_{AE}` are supported by a finite-dimensional subspace `K` of
`H_{AE}` (equivalently: they have finite rank; the least such `K` is
`supp ρ̂_{AE} ∨ supp σ̂_{AE}`), and let `d = dim K`, `ε = ½‖ρ̂ − σ̂‖₁` and
`g(ε) = (1 + ε) log(1 + ε) − ε log ε`. Then
1. `I(A:B|C)_ρ` and `I(A:B|C)_σ` are finite;
2. `|I(A:B|C)_ρ − I(A:B|C)_σ| ≤ 2ε log d + 2g(ε)` (16);
3. if `ρ̂` and `σ̂` are qc-states with respect to `(AE)(BC)`,
   `ρ̂ = Σᵢ pᵢ ρ̂ᵢ^{AE} ⊗ |i⟩⟨i|_{BC}`, `σ̂ = Σᵢ qᵢ σ̂ᵢ^{AE} ⊗ |i⟩⟨i|_{BC}` with one orthonormal family
   `{|i⟩}` of `H_{BC}`, then `|I(A:B|C)_ρ − I(A:B|C)_σ| ≤ ε log d + 2g(ε)`;
4. if `τ₊, τ₋` are the normalized positive and negative parts of `σ̂ − ρ̂`
   (`σ̂ − ρ̂ = ε(τ₊ − τ₋)`, `τ±` states with orthogonal supports) and `ω ↦ I(A:B|C)_ω` is concave or
   convex on the convex hull of `ρ, σ, Tr_E τ₊, Tr_E τ₋`, then
   `|I(A:B|C)_ρ − I(A:B|C)_σ| ≤ 2ε log d + g(ε)`. -/
theorem proposition_1 {A B C E : Type} [Countable A] [Countable B] [Countable C] [Countable E]
    (ρh σh : State ((A × (B × C)) × E)) (K : Submodule ℂ (Hilbert (A × E)))
    [FiniteDimensional ℂ K]
    (hρ : SupportedIn (marginalAE ρh.coefficients) K)
    (hσ : SupportedIn (marginalAE σh.coefficients) K) :
    let ρ := partialTraceSecond ρh.coefficients
    let σ := partialTraceSecond σh.coefficients
    let ε := (extendedHalfTraceDistance ρh.coefficients σh.coefficients).toReal
    let d : ℝ := Module.finrank ℂ K
    (qcmi ρ < ⊤ ∧ qcmi σ < ⊤) ∧
    |(qcmi ρ).toReal - (qcmi σ).toReal| ≤ 2 * ε * Real.log d + 2 * g ε ∧
    (∀ (e f : CountableStateEnsemble (A × E)) (b : ℕ → Hilbert (B × C)), QCFamily e f b →
      ρh.coefficients = qcExtension e b → σh.coefficients = qcExtension f b →
      |(qcmi ρ).toReal - (qcmi σ).toReal| ≤ ε * Real.log d + 2 * g ε) ∧
    (∀ τp τm : State ((A × (B × C)) × E), OrthogonalSupports τp.coefficients τm.coefficients →
      σh.coefficients - ρh.coefficients = (ε : ℂ) • (τp.coefficients - τm.coefficients) →
      (ConcaveOn ℝ (convexHull ℝ {ρ, σ, partialTraceSecond τp.coefficients,
          partialTraceSecond τm.coefficients}) (fun ω => (qcmi ω).toReal) ∨
        ConvexOn ℝ (convexHull ℝ {ρ, σ, partialTraceSecond τp.coefficients,
          partialTraceSecond τm.coefficients}) (fun ω => (qcmi ω).toReal)) →
      |(qcmi ρ).toReal - (qcmi σ).toReal| ≤ 2 * ε * Real.log d + g ε) := by sorry

end ShirokovInputDim
