-- Prove2me | Theorems.hex_52.hex_af.Thm_IncoherentPurity_Adaptive_likelihood_bootstrap
-- name    : IncoherentPurity.Adaptive.likelihood_bootstrap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:01:15.942907+00:00
-- url     : https://prove2.me/theorems/52af56cb-1880-44b0-86f5-27e748dd8d34
-- title:
--   Bootstrapping bound for Gaussian-averaged likelihood ratios
-- statement:
--   **Bootstrapping bound for likelihood ratios (deterministic form).**
--
--   Let $T$ be a finite index set and $z_i\in\mathbb R^m$ for $i\in T$. Let $L$ be a function on subsets of $T$ with $L(\emptyset)=1$ that obeys the Gaussian product recursion
--   $$L(S\cup\{j\})=L(S)+v\sum_{i\in S}\langle z_i,z_j\rangle\,L(S\setminus\{i\})\qquad(S\subseteq T,\ j\in T\setminus S).$$
--   Set
--   $$H_T=\sum_{i\in T}\frac{L(T\setminus\{i\})}{L(T)}\,z_i .$$
--   Assume, for constants $v,\delta,B,\kappa\ge0$:
--
--   1. $|z_i|\le\delta$ for every $i\in T$;
--   2. $\bigl|\sum_{i\in S}b_iz_i\bigr|\le B$ for every $S\subseteq T$ and all coefficients $|b_i|\le1$;
--   3. $\bigl|\sum_{i\in T}z_i\bigr|\le\kappa$;
--   4. $20v\delta B\le1$.
--
--   Then $L(S)>0$ for every $S\subseteq T$, and for every integer $D\ge0$,
--   $$|H_T|\le2(\kappa+\delta D)+\frac{2B}{8^D}.$$
--
--   This is the deterministic core of the bootstrapping argument of Chen–Huang–Li–Liu, which controls the gradient of the Gaussian-averaged likelihood ratio by the running sum of the increments. The base case here is an induction over all subsets that uses only $20v\delta B\le1$.
-- source:
--   Chen, Huang, Li, Liu, arXiv:2204.07155v2, Lemma 6.7 (bootstrapping, Section 6.3, pp.19-21); base case replaces Lemma 6.13 by an induction over all subsets

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- CLHL22 Lemma 6.7 (bootstrapping, §6.3, pp.19–21), deterministic, in abstract form: `L` is any
set function obeying the recursion of Lemma 6.5, `H_T = Σ_{i∈T} (L(T∖i)/L(T)) zᵢ` and
`K_T = Σ_{i∈T} zᵢ`. Signed partial sums are bounded by `B` (Lemma 6.12). The base case
replaces Lemma 6.13 by an induction over all subsets (`‖H_S‖ ≤ 2B`, valid since `20 v δ B ≤ 1`),
then `D` rounds of contraction on sets missing at most `D` indices give the bound. -/
theorem likelihood_bootstrap (m : ℕ) (v δ B κ : ℝ) (hv : 0 ≤ v) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hκ : 0 ≤ κ) (z : ℕ → Vec m) (T : Finset ℕ) (L : Finset ℕ → ℝ) (hL0 : L ∅ = 1)
    (hrec : ∀ S ⊆ T, ∀ j ∈ T, j ∉ S →
      L (insert j S) = L S + v * ∑ i ∈ S, dot (z i) (z j) * L (S.erase i))
    (hz : ∀ i ∈ T, normSq (z i) ≤ δ ^ 2)
    (hsigned : ∀ S ⊆ T, ∀ b : ℕ → ℝ, (∀ i, |b i| ≤ 1) → normSq (∑ i ∈ S, b i • z i) ≤ B ^ 2)
    (hK : normSq (∑ i ∈ T, z i) ≤ κ ^ 2) (hsmall : 20 * v * δ * B ≤ 1) :
  (∀ S ⊆ T, 0 < L S) ∧ ∀ D : ℕ,
    Real.sqrt (normSq (∑ i ∈ T, (L (T.erase i) / L T) • z i)) ≤
      2 * (κ + δ * D) + 2 * B / 8 ^ D := by
  sorry

end IncoherentPurity.Adaptive
