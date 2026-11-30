-- Prove2me | Theorems.hex_86.hex_d3.Thm_FullHolant_Supplement_lemma_F_9_6_contraction_scalars
-- name    : FullHolant.Supplement.lemma_F_9_6_contraction_scalars
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:44:06.685518+00:00
-- url     : https://prove2.me/theorems/86d3cb78-6289-5a9b-a70a-df0bfcbe90c1
-- title:
--   Lemmas F.9.4 and F.9.6 — $X$-edge contraction scalars $2$ and $1$, a common disjoint pair for $|V|\ge 6$, and positive coefficient ratios
-- statement:
--   Let $X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. Contracting two variables $a, b$ through an $X$-edge sums over $x_a \neq x_b$.
--
--   1. **Deleting a matching edge.** If $a, b$ are the two ends of one factor $X_{ab}$, the contraction leaves the scalar
--   $$X_{01} + X_{10} = 2.$$
--   2. **Splicing two edges.** If $a$ is matched to $u$ and $b$ to $v$, the contraction replaces $X_{ua}X_{bv}$ by
--   $$X_{u0}X_{1v} + X_{u1}X_{0v} = X_{uv} \qquad (u, v \in \{0,1\}),$$
--   so the result is again an $X$-matching product, with scalar $1$.
--   3. **A common disjoint pair.** Let $|V| = n \ge 6$. For any two pairs $e, f \subseteq V$ there is a pair $g$ disjoint from both. In particular the graph of disjoint pairs on $V$ is connected.
--   4. **Positive ratios.** Let $n \ge 6$ and let $\lambda_e \in \mathbb C^\times$ be attached to the pairs $e \subseteq V$. Suppose $\lambda_e/\lambda_f \in \{1, 2, 1/2\}$ whenever $e \cap f = \emptyset$. Then $\lambda_e/\lambda_f$ is a positive real number for every two pairs $e, f$.
--
--   Items 1–2 give the multiplicities $m_{ef} \in \{1, 2\}$ in the commutation identity $\partial_f\partial_e F = m_{ef}\lambda_e X^{P'}$ used in Lemmas F.9.4 and F.9.6. Items 3–4 show that dividing by the single scalar $c = \lambda_{e_0}$ makes every contraction coefficient positive real, the normalization needed for the real-valued reconstruction theorem.
--
--   **Formalization Note.** Pairs are two-element `Finset`s of `Fin n`. Item 4 concludes that each ratio equals the image of a positive real number in $\mathbb C$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.4 ('Contracting any pair in an X-matching product gives another nonzero X-matching product: it either removes a matching edge with scalar 2, or splices two edges with scalar 1'), p.F-61 (PDF p.79); proof of Lemma F.9.6 ('commutation identifies their supports and gives λ_e/λ_f = m_fe/m_ef ∈ {1, 2, 1/2}. The graph of disjoint pairs on V is connected: two intersecting pairs have a common disjoint pair since |V| ≥ 6. Fix one pair e_0 and take c = λ_{e_0}. Every contraction of G = c^{-1}F is therefore real ... with a positive coefficient'), pp.F-62–F-63 (PDF pp.80–81).

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FullHolant.Supplement

theorem lemma_F_9_6_contraction_scalars :
    ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 2) ∧
    (∀ u v : Fin 2,
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) u 0 * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1 v +
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) u 1 * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 v =
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) u v) ∧
    (∀ n : ℕ, 6 ≤ n → ∀ e f : Finset (Fin n), e.card = 2 → f.card = 2 →
      ∃ g : Finset (Fin n), g.card = 2 ∧ Disjoint g e ∧ Disjoint g f) ∧
    (∀ n : ℕ, 6 ≤ n → ∀ lam : Finset (Fin n) → ℂ,
      (∀ e : Finset (Fin n), e.card = 2 → lam e ≠ 0) →
      (∀ e f : Finset (Fin n), e.card = 2 → f.card = 2 → Disjoint e f →
        lam e / lam f = 1 ∨ lam e / lam f = 2 ∨ lam e / lam f = 1 / 2) →
      ∀ e f : Finset (Fin n), e.card = 2 → f.card = 2 →
        ∃ r : ℝ, 0 < r ∧ lam e / lam f = (r : ℂ)) := by sorry

end FullHolant.Supplement
