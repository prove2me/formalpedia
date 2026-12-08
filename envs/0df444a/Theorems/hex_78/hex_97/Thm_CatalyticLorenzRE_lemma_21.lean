-- Prove2me | Theorems.hex_78.hex_97.Thm_CatalyticLorenzRE_lemma_21
-- name    : CatalyticLorenzRE.lemma_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:48.404263+00:00
-- url     : https://prove2.me/theorems/7897e9c1-bf72-5ccc-8d59-4174e52c4ef9
-- title:
--   Lemma 21 — finite sums of rescaled qubit product differences Δ_{C_εₙ,C_εₙ} approximate every Lipschitz u with ∫u/γ = ∫u/γ² = 0
-- statement:
--   **Lemma 21** (for the explicit family (D.54)). The pairs $C_\epsilon$, $0<\epsilon<\sqrt3/2$, are pairs of full-rank qubit states with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$; and for every real function $u$, Lipschitz on $[0,\infty)$, supported in a compact interval $[a,b]\subset(0,\infty)$, with $\int_0^\infty u(\gamma)/\gamma\,d\gamma=0$ and $\int_0^\infty u(\gamma)/\gamma^2\,d\gamma=0$ (D.31), there are $\epsilon_n\in(0,\sqrt3/2)$ strictly decreasing to $0$, and finite sums $v_n(\gamma)=\sum_{j=1}^{m_n}r_{j,n}\Delta_{C_{\epsilon_n},C_{\epsilon_n}}(\gamma/s_{j,n})$ with $r_{j,n}\in\mathbb R$, $s_{j,n}>0$, such that $\|v_n-u\|_\infty\to0$ and all $v_n$ and $u$ are supported in one compact interval $I\subset(0,\infty)$.
--
--   Differences from the source:
--   - encoding: h ⊙ k for arbitrary admissible curves "by uniform classical approximation" (Definition 17) → `cprod h k γ` = the common limit of (h_{X_n} ⊙ h_{Y_n})(γ) over all approximating sequences in fixed sectors (`ProdLimit`), 0 if none; reason: the paper's definition; existence and independence of the limit are the conjuncts of `classical_product_props`, not built into the definition
--   - encoding: ‖f_n − g‖∞ → 0 → `UnifConv`: ∀ ε > 0, ∃ N, ∀ n ⩾ N, ∀ γ ⩾ 0, |f_n(γ) − g(γ)| ⩽ ε; reason: equivalent to convergence of the sup distance to 0
--   - generalization: "There is a family of full-rank qubit pairs C_ϵ" → the explicit family C_ε of (D.54), ε ∈ (0, √3/2); reason: an explicit family is a witness of the existential; the paper's proof uses this family
--   - encoding: ϵ_n ↓ 0 → ε_n > 0, strictly decreasing (`StrictAnti`), tending to 0; reason: reading of ↓ as decreasing to 0; the strict version is the stronger claim
--   - encoding: real Lipschitz function u supported in a compact interval of (0,∞) → u Lipschitz on Ici 0 with supp0 u ⊆ Icc a b, 0 < a < b; reason: u lives on [0,∞), the domain of curve differences (p. 23)
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Lemma 21, p. 26

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Lemma 21** (Finite approximation by qubit differences; arXiv:2607.01712v4, Lemma 21 and (D.52),
p. 26), stated for the explicit family (D.54). The pairs `C_ε`, `0 < ε < √3/2`, are full-rank qubit
pairs, and for every real Lipschitz `u` supported in a compact interval of `(0, ∞)` with
`∫₀^∞ u(γ)/γ dγ = 0` and `∫₀^∞ u(γ)/γ² dγ = 0` (D.31) there are finite sums
`vₙ(γ) = ∑ⱼ rⱼ,ₙ Δ_{C_{εₙ},C_{εₙ}}(γ/sⱼ,ₙ)`, `rⱼ,ₙ ∈ ℝ`, `sⱼ,ₙ > 0`, `εₙ ↓ 0`, with
`‖vₙ - u‖∞ → 0` and all `vₙ` and `u` supported in one compact interval `I ⊂ (0, ∞)`. -/
theorem lemma_21 :
    (∀ ε : ℝ, 0 < ε → ε < Real.sqrt 3 / 2 →
      (Ceps ε).IsQ ∧ IsFullRankQubit (rhoEps ε) sigmaQ) ∧
    ∀ u : ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K u (Set.Ici 0)) →
      (∃ a b : ℝ, 0 < a ∧ a < b ∧ supp0 u ⊆ Set.Icc a b) →
      (∫ γ in Set.Ioi (0 : ℝ), u γ / γ) = 0 → (∫ γ in Set.Ioi (0 : ℝ), u γ / γ ^ 2) = 0 →
      ∃ (ε : ℕ → ℝ) (m : ℕ → ℕ) (r s : (n : ℕ) → Fin (m n) → ℝ),
        (∀ n, 0 < ε n ∧ ε n < Real.sqrt 3 / 2) ∧ StrictAnti ε ∧
        Filter.Tendsto ε Filter.atTop (nhds 0) ∧ (∀ n j, 0 < s n j) ∧
        UnifConv (fun n => prodDiffSum (r n) (s n) (fun _ => Ceps (ε n)) (fun _ => Ceps (ε n)))
          u ∧
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ supp0 u ⊆ Set.Icc a b ∧
          ∀ n, supp0 (prodDiffSum (r n) (s n) (fun _ => Ceps (ε n)) (fun _ => Ceps (ε n))) ⊆
            Set.Icc a b := by sorry

end CatalyticLorenzRE
