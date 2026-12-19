-- Prove2me | Theorems.hex_64.hex_cc.Thm_SelectionBiasReg_theorem_4_3_v2
-- name    : SelectionBiasReg.theorem_4_3_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:58:04.293909+00:00
-- url     : https://prove2.me/theorems/64cc82dc-6799-5e6f-ade1-b9fe74a3e8e3
-- title:
--   Theorem 4.3 — finite-sample estimation of $f^\star$ under Condition 2 and Assumption 1 (corrected: rate function codomain; covers inside the classes)
-- statement:
--   Let $\Theta\subseteq F\times S\times D\times Q$ on $\mathbb R^d$, with $(F,D,Q)$ satisfying Assumption 1 with constants $(\sigma,L)$ w.r.t. $\mu$. Fix $\eta\in(0,1)$ and let $\Theta$ satisfy Condition 2 with rate $R$. Then there is an estimator with the following guarantee. Let $\varepsilon\in(0,\eta/2)$ with $R(\varepsilon)>0$ and $\delta\in(0,1)$. Let $\theta^\star\in\Theta$ have $E[s^\star(X,Y)]\ge\eta$. Given $n\ge 2048\log(2M(\eta R(\varepsilon)/C)/\delta)/R(\varepsilon)^2$ i.i.d. samples from $C_{\theta^\star}$, the estimator outputs $\hat f$ with $E_{X\sim D^\star}|f^\star(X)-\hat f(X)|\le\varepsilon$ with probability at least $1-\delta$. Here $M(\gamma)=N_{\gamma,L^1(\mu_X)}(F)N_{\gamma,L^1(\mu)}(S)N_{\gamma,TV}(D)N_{\gamma,TV}(Q)$ must be finite, each $N_{\gamma,d}(H)$ being the least size of a finite subset of $H$ that $\gamma$-covers $H$, and $C=\max\{3072,1536L/\sigma,768/\sigma^2\}$.
--
--   Differences from the source:
--   - correction: Condition 2 with rate $R:\mathbb R_{\ge0}\to(0,1)$ for every $\varepsilon\ge0$ → Condition 2 with $R\ge0$ on $[0,\infty)$ (`Condition2`) and the hypothesis $R(\varepsilon)>0$ at the $\varepsilon$ used; reason: the printed condition fails for every nonempty class (take $\theta=\theta'$, $\varepsilon=0$: $0\ge R(0)>0$); the paper's own rates have $R(0)=0$ (Lemma C.6, p. 58) and are unbounded (Theorem 5.14, p. 40); $R(\varepsilon)>0$ is implied by the printed codomain
--   - reading: $n=O(R(\varepsilon)^{-2}\log(M(\eta R(\varepsilon)/C)/\delta))$ with a sufficiently large universal $C\ge1$ → $n\ge2048\log(2M(\eta R(\varepsilon)/C)/\delta)/R(\varepsilon)^2$ with $C=\max\{3072,1536L/\sigma,768/\sigma^2\}$; reason: the constants of the proof (pp. 20–22: $\zeta=R(\varepsilon)/32$, $n\ge2\log(2|N_\zeta|/\delta)/\zeta^2$, Theorem B.1 at accuracy $\zeta/2$)
--   - reading: $(\sigma,L)=(\Omega(1),O(1))$ → fixed $\sigma\in(0,1]$, $L>0$; $C$ depends only on them; reason: Assumption 1 treats $\sigma,L$ as constants; $\sigma\le1$ as in Theorem B.1
--   - reading: there exists an estimator such that for any $\varepsilon,\delta$ → the estimator receives the accuracy $\varepsilon$ and the sample size $n$; it does not depend on $\delta$ or $\theta^\star$; reason: the proof's estimator fixes $\zeta=R(\varepsilon)/32$ (Step 1) and uses no $\delta$
--   - encoding: covering numbers and the probability of success → $\mathbb N\cup\{\infty\}$-valued $M$ (finite in the sample-size clause); failure probability as the outer measure of the $n$-fold product law; $E[s^\star]$ and the $L^1(D^\star)$ error as extended integrals; reason: no junk values; at least as strong as for a measurable estimator
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
--   - encoding: feature space $\mathcal X\subseteq\mathbb R^d$ (the reference law $\mu$ lives on $\mathbb R^d\times\mathbb R$) → $\mathcal X=\mathbb R^d$; reason: a class on $\mathcal X\subseteq\mathbb R^d$ embeds by extending every regressor and selector by one fixed function off $\mathcal X$ and every law by zero mass there; distances, covering numbers and censored laws are unchanged
--   - encoding: $\sigma$-smoothness $P(z)\le\mu_0(z)/\sigma$ on $\mathrm{supp}(P)$ → $P(A)\le\mu_0(A)/\sigma$ for measurable $A$; reason: same condition for laws with densities
--   - correction: $N_{\gamma,d}(H)$ is the size of a $\gamma$-cover of $H$ → the least size of a $\gamma$-cover consisting of elements of $H$ (`coverNumIn`); reason: this is the paper's notion ("a finite subset of a class", p. 20) and what the proof of Theorem B.1 uses; the superseded formalization allowed arbitrary cover elements, and an element that is not a probability measure is at formal total-variation distance $0$ from every law, so $N_{\gamma,TV}(D)$ and $N_{\gamma,TV}(Q)$ were at most $1$ for all classes
--
--   **Formalization Note.** This statement supersedes `SelectionBiasReg.theorem_4_3`, which is false as formalized because its covering numbers (`coverNum`, `coverProduct`) admit cover elements outside the classes. Here $M(\cdot)$ is `coverProductIn` of `Def_SelectionBiasReg_Regularity_v2`. Nothing else is changed.
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem 4.3, p. 19

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity
import Definitions.hex_71.hex_a3.Def_SelectionBiasReg_Regularity_v2
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem 4.3 (Finite-Sample Estimation)** (Kher, Lee, Mehrotra and Zampetakis,
arXiv:2609.38608v1, Theorem 4.3, p. 19; corrected: rate function codomain). Let
`Θ ⊆ F × S × D × Q` be a joint concept class on `X = ℝ^d`, and suppose `(F, D, Q)` satisfy
Assumption 1 with constants `(σ, L)` w.r.t. a known distribution `μ` on `ℝ^d × ℝ`. Fix
`η ∈ (0, 1)` and suppose `Θ` satisfies Condition 2 with rate function `R`. Then there is an
estimator such that, for any `ε ∈ (0, η/2)` with `R(ε) > 0` and any `δ ∈ (0, 1)`, given `n` i.i.d.
samples from the censored law `C⋆` of any `θ⋆ = (f⋆, s⋆, D⋆, Q⋆) ∈ Θ` with `E[s⋆(X, Y)] ≥ η`, the
output `f̂` satisfies `E_{X∼D⋆}|f⋆(X) − f̂(X)| ≤ ε` with probability at least `1 − δ`, as soon as
`n ≥ 2048 · log(2 M(ηR(ε)/C) / δ) / R(ε)²` with
`M(γ) = N_{γ,L¹(μ_X)}(F) · N_{γ,L¹(μ)}(S) · N_{γ,TV}(D) · N_{γ,TV}(Q)` finite and
`C = max{3072, 1536 L/σ, 768/σ²}`.

**Formalization Note.**
* Condition 2 is the corrected condition (rate `R ≥ 0`, see `Condition2`); the printed codomain
  `(0, 1)` makes it unsatisfiable, and `R(ε) > 0` (implied by the printed codomain) is assumed at
  the `ε` used.
* The paper's `n = O(R(ε)^{-2} log(M(ηR(ε)/C)/δ))` with a "sufficiently large universal constant
  `C ≥ 1`" is pinned to the constants of its proof (pp. 20–22): `ζ = R(ε)/32`,
  `n ≥ 2 log(2|N_ζ|/δ)/ζ²`, and `|N_ζ| ≤ M(ηR(ε)/C)` for `C = thm43Constant σ L` (Theorem B.1 at
  accuracy `ζ/2`). `C` depends only on `(σ, L)`, which Assumption 1 treats as constants.
* The estimator `est ε n` may depend on the class, `μ`, `σ`, `L`, `η`, the accuracy `ε` and the
  sample size `n`, never on `θ⋆` or `δ` (it is chosen before them; the proof's Yatracos selection
  over the cover `N_ζ`, `ζ = R(ε)/32`, uses no `δ`). It is an arbitrary map from samples to regressors; the
  failure event is measured with the outer measure of the `n`-fold product law, which is at least
  as strong as a statement about a measurable estimator.
* `M(·)` is `ℕ∞`-valued; the sample-size clause requires it to be finite, so an infinite cover
  makes the claim vacuous rather than wrong. `E[s⋆(X, Y)]` and the `L¹(D⋆)` error are
  extended-nonnegative integrals.
* `M(·)` is `coverProductIn`: the covering numbers are those of covers contained in the classes
  ("a ζ-cover is a finite subset of a class", p. 20). This is the only difference from the
  superseded `SelectionBiasReg.theorem_4_3`, whose `coverProduct` allowed arbitrary cover
  elements; a cover element that is not a probability measure is at `tvDist` `0` from every law,
  so there `N_{γ,TV}(D)` and `N_{γ,TV}(Q)` were at most `1` for all classes. -/
theorem theorem_4_3_v2 {d : ℕ} (F : Set (Rd d → ℝ)) (S : Set (Rd d → ℝ → ℝ))
    (D : Set (Measure (Rd d))) (Q : Set (ℝ → ℝ)) (hcl : ClassesWF F S D Q)
    (Θ : Set (Tuple (Rd d))) (hΘ : Θ ⊆ cartesian F S D Q)
    (μ : Measure (Rd d × ℝ)) [IsProbabilityMeasure μ] (σ L : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hL : 0 < L) (hA1 : Assumption1 F D Q μ σ L) (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (R : ℝ → ℝ) (hC2 : Condition2 Θ R) :
    ∃ est : ℝ → (n : ℕ) → (Fin n → Rd d × Option ℝ) → (Rd d → ℝ),
      ∀ ε δ : ℝ, 0 < ε → ε < η / 2 → 0 < δ → δ < 1 → 0 < R ε →
        ∀ n : ℕ, coverProductIn F S D Q μ (η * R ε / thm43Constant σ L) ≠ ⊤ →
          2048 * Real.log (2 * ((coverProductIn F S D Q μ (η * R ε / thm43Constant σ L)).toNat : ℝ)
            / δ) / R ε ^ 2 ≤ n →
          ∀ θ ∈ Θ, ENNReal.ofReal η ≤ selectionRate θ →
            Measure.pi (fun _ : Fin n => θ.law)
                {S' | ENNReal.ofReal ε < ∫⁻ x, ENNReal.ofReal |θ.f x - est ε n S' x| ∂θ.D}
              ≤ ENNReal.ofReal δ := by sorry

end SelectionBiasReg
