-- Prove2me | Theorems.hex_4b.hex_08.Thm_FullHolant_Supplement_proposition_F_A_6_induced_family_overlap
-- name    : FullHolant.Supplement.proposition_F_A_6_induced_family_overlap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:59:20.744565+00:00
-- url     : https://prove2.me/theorems/4b08a81b-5a75-560b-85d9-c93ddbec293e
-- title:
--   Proposition F.A.6 — a matching family induced by a global perfect matching has $P_A\cap P_B\ne\emptyset$ for some intersecting $A\ne B$
-- statement:
--   Let $\sigma$ be a perfect matching of $n\ge6$ variables, given as a fixed-point-free involution. For a pair $\{a,e\}$ let $\kappa_{\{a,e\}}(\sigma)$ be the matching of the residual variables obtained by the deletion-and-splicing rule:
--   $$\kappa_{ae}(u)=\begin{cases}\sigma(e),&\sigma(u)=a,\\\sigma(a),&\sigma(u)=e,\\\sigma(u),&\text{otherwise}.\end{cases}$$
--   That is, the edge $\{a,e\}$ is deleted if it belongs to $\sigma$; otherwise the mates of $a$ and $e$ are spliced together, and every other edge is retained.
--
--   Then there are distinct pairs $A=\{a,b\}$ and $B=\{a,c\}$, which intersect in $a$, and a residual edge common to both induced matchings. That is, some $u\notin A\cup B$ satisfies
--   $$\kappa_A(u)=\kappa_B(u)\notin A\cup B .$$
--   In the notation of the paper, the family $P_e=\kappa_e(\sigma)$ has $P_A\cap P_B\ne\emptyset$ for some $A\ne B$ with $A\cap B\ne\emptyset$.
--
--   For $n=8$, this is the assertion of Proposition F.A.6 about the seven matching families induced by a global perfect matching. These families therefore fall under the overlap case of Lemma F.9.8, which yields a matching product, and only the two translation families of Equation (F.62) remain.
--
--   **Formalization Note.** The splicing rule is given by a function $\kappa(a,e,u)$ specified by the displayed cases, as in `lemma_F_6_22_matching_closure`. A common residual edge of $\kappa_A$ and $\kappa_B$ is recorded by its endpoint $u$ and the shared mate $\kappa_A(u)=\kappa_B(u)$, both outside $A\cup B$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Proposition F.A.6 ('Seven are induced by a global perfect matching M on eight variables, meaning P_e = κ_e(M) under the same deletion-and-splicing rule. Each of these seven families has P_A ∩ P_B ≠ ∅ for some distinct pairs A, B with A ∩ B ≠ ∅.'), p.F-77 (PDF p.95); deletion-and-splicing rule κ_r, proof of Lemma F.9.9, p.F-64 (PDF p.82); Lemma F.9.8, p.F-63.

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem proposition_F_A_6_induced_family_overlap {n : ℕ} (hn : 6 ≤ n) (σ : Equiv.Perm (Fin n)) (hfix : ∀ u, σ u ≠ u)
    (hinv : ∀ u, σ (σ u) = u) (κ : Fin n → Fin n → Fin n → Fin n)
    (hκ : ∀ a e u, κ a e u = if σ u = a then σ e else if σ u = e then σ a else σ u) :
    ∃ a b c : Fin n, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧
      ∃ u : Fin n, u ≠ a ∧ u ≠ b ∧ u ≠ c ∧
        κ a b u = κ a c u ∧ κ a b u ≠ a ∧ κ a b u ≠ b ∧ κ a b u ≠ c := by sorry

end FullHolant.Supplement
