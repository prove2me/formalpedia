-- Prove2me | Theorems.hex_b1.hex_48.Thm_ColorfulSteinitz_barany_grinberg_signs
-- name    : ColorfulSteinitz.barany_grinberg_signs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:47:43.16263+00:00
-- url     : https://prove2.me/theorems/b148cd9b-e1af-5e87-9fb4-29e21f8ecdac
-- title:
--   Bárány–Grinberg: signs with all partial sums in $(2d-1)K$
-- statement:
--   Let $E$ be a real normed space of dimension $d\ge1$ and let $L\ge0$. For every finite sequence $w_1,\dots,w_N\in E$ with $\|w_i\|\le L$ there are signs $\varepsilon_1,\dots,\varepsilon_N\in\{-1,1\}$ such that
--
--   $$\Big\|\sum_{i=1}^m\varepsilon_iw_i\Big\|\le(2d-1)\,L\qquad\text{for every }m\in\{0,1,\dots,N\}.$$
--
--   This is the sign-sequence theorem of Bárány and Grinberg, quoted as Theorem 2.1 in Bárány's matrix version of the Steinitz lemma, there for the unit ball $K$ of a norm on $\mathbb R^d$, i.e. $L=1$. Via Lemma 2.1 it gives the sign constant $V(K)\le2d-1$ for matrices. With the transference $U(K)\le2V(K)$ (Theorem 2.2) it yields the matrix Steinitz bound $4d-2$ behind the colourful Steinitz lemma.
--
--   **Formalization Note** The space is an arbitrary finite-dimensional real normed space with $\mathrm{finrank}=d$; partial sums are indexed by $i<m$ in $\mathrm{Fin}\,N$.
-- source:
--   I. Bárány, A matrix version of the Steinitz lemma, arXiv:2308.10102v2, p. 3, Theorem 2.1 ('If a_1, ..., a_N ∈ K, then there are signs ε_1, ..., ε_N ∈ {−1, 1} such that ∥Σ_{i=1}^m ε_i a_i∥ ≤ 2d − 1 for every m ∈ [N]'), due to Bárány–Grinberg, Linear Algebra Appl. 41 (1981); proof: Bárány, On the power of linear dependencies (Building Bridges, 2008), Theorem 5.1 and the remark after its proof.

import Mathlib

namespace ColorfulSteinitz

theorem barany_grinberg_signs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : ℕ) (hd : Module.finrank ℝ E = d) (hd1 : 1 ≤ d)
    (L : ℝ) (hL : 0 ≤ L) (N : ℕ) (w : Fin N → E) (hw : ∀ i, ‖w i‖ ≤ L) :
    ∃ ε : Fin N → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ m : ℕ, m ≤ N →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < m), ε i • w i‖ ≤
        (2 * d - 1 : ℝ) * L := by
  sorry

end ColorfulSteinitz
