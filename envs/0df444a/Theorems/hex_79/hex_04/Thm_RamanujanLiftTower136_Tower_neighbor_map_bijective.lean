-- Prove2me | Theorems.hex_79.hex_04.Thm_RamanujanLiftTower136_Tower_neighbor_map_bijective
-- name    : RamanujanLiftTower136.Tower.neighbor_map_bijective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:54:55.635126+00:00
-- url     : https://prove2.me/theorems/7904ee90-1c5a-58e1-a191-5b989834742b
-- title:
--   Lemma 6.1: $\varphi_{\mathrm{adj}\,g}$ inverts $\varphi_g$, so each neighbor map is a bijection of $\mathbb Z_2$
-- statement:
--   This is the last step of the proof of Lemma 6.1: "The inverse matrix has the same scalar-modulo-2 property, so $\varphi_g$ is a bijection of $\mathbb Z_2$."
--
--   **Setting.** Let $g=\begin{pmatrix}a&2B\\c&e\end{pmatrix}$ with $a,B,c,e\in\mathbb Z_2$ and odd determinant $ae-2Bc$, and let
--   $$\varphi_g(t)=\frac{at+B}{2ct+e}.$$
--
--   **Statement.**
--
--   1. **The adjugate has the same shape.** The adjugate
--   $$\operatorname{adj}g=\begin{pmatrix}e&-2B\\-c&a\end{pmatrix}$$
--   again has an even upper-right entry and the same odd determinant. Up to the unit scalar $\det g$, it is $g^{-1}$.
--
--   2. **Two-sided inverse.** For every $t\in\mathbb Z_2$,
--   $$\varphi_{\operatorname{adj}g}(\varphi_g(t))=t,\qquad \varphi_g(\varphi_{\operatorname{adj}g}(t))=t .$$
--
--   3. **Bijectivity.** $\varphi_g:\mathbb Z_2\to\mathbb Z_2$ is a bijection.
--
--   Combined with the reduction compatibility of Lemma 6.1, this is why each neighbor rule $f_j=\varphi_{g_j}$ is a permutation of $\mathbb Z_2$ and of every $\mathbb Z/2^n\mathbb Z$.
--
--   **Formalization Note** `phi` is the platform map; `Matrix.adjugate` is Mathlib's adjugate.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 6, proof of Lemma 6.1 (Dyadic isometry): 'The determinant and both denominator factors are odd. This proves the valuation identity. The inverse matrix has the same scalar-modulo-2 property, so φ_g is a bijection of Z2.'

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower
theorem neighbor_map_bijective :
    ∀ (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (A B C E : ℤ_[2]),
      g 0 0 = A → g 0 1 = 2 * B → g 1 0 = C → g 1 1 = E → IsUnit (A * E - 2 * B * C) →
      (g.adjugate 0 0 = E ∧ g.adjugate 0 1 = 2 * (-B) ∧ g.adjugate 1 0 = -C ∧
        g.adjugate 1 1 = A) ∧
      (∀ t : ℤ_[2], phi g.adjugate (phi g t) = t) ∧
      (∀ t : ℤ_[2], phi g (phi g.adjugate t) = t) ∧
      Function.Bijective (phi g) := by sorry
end RamanujanLiftTower136.Tower
