-- Prove2me | Theorems.hex_ac.hex_0a.Thm_FullHolant_Supplement_lemma_F_9_6_conj_rev_contractions
-- name    : FullHolant.Supplement.lemma_F_9_6_conj_rev_contractions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:48:36.700126+00:00
-- url     : https://prove2.me/theorems/ac0a79ad-5895-5d0f-a93e-73ffda11148f
-- title:
--   Lemma F.9.6 — pair contraction commutes with conjugation and complement reversal, so $G-\bar G$ and $G-G^{\mathrm{rev}}$ have zero contractions
-- statement:
--   Let $G : \{0,1\}^n \to \mathbb C$. For distinct variables $i \neq j$, let $\partial_{ij}$ be the contraction through one $X$-edge,
--   $$(\partial_{ij} H)(x) = H(x_{i \leftarrow 0,\, j \leftarrow 1}) + H(x_{i \leftarrow 1,\, j \leftarrow 0}),$$
--   which does not depend on $x_i, x_j$. Write $\bar G(y) = \overline{G(y)}$ for coefficientwise conjugation and $G^{\mathrm{rev}}(y) = G(\bar y)$, where $\bar y$ is the bitwise complement.
--
--   1. **Conjugation commutes with contraction:** $\partial_{ij}\bar G = \overline{\partial_{ij} G}$.
--   2. **Complement reversal commutes with contraction:** $(\partial_{ij} G^{\mathrm{rev}})(x) = (\partial_{ij} G)(\bar x)$.
--   3. **Vanishing differences.** If $\partial_{ij} G$ is real-valued and complement-invariant, i.e. $\overline{(\partial_{ij}G)(x)} = (\partial_{ij}G)(x)$ and $(\partial_{ij}G)(\bar x) = (\partial_{ij}G)(x)$ for all $x$, then
--   $$\partial_{ij}\bigl(G - \bar G\bigr) = 0 \qquad\text{and}\qquad \partial_{ij}\bigl(G - G^{\mathrm{rev}}\bigr) = 0.$$
--
--   In Lemma F.9.6, after the common scalar $c$ makes every pair contraction of $G = c^{-1}F$ real and complement-invariant, this lemma shows that all pair contractions of the EO tensors $G - \bar G$ and $G - G^{\mathrm{rev}}$ vanish. Lemma F.9.3 then forces both differences to be zero, so $G$ is real-valued and complement-invariant (ARS).
--
--   **Formalization Note.** The contraction is a function `contr` specified by the hypothesis `hcontr`. It is evaluated on full strings $x$, whose coordinates $i, j$ are overwritten. Conjugation is `starRingEnd ℂ`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.6 ('Every contraction of G = c^{-1}F is therefore real and complement-invariant, with a positive coefficient. Let Ḡ denote coefficientwise conjugation and G^rev(x) = G(x̄). Contraction commutes with both operations. Hence every pair contraction of G − Ḡ and of G − G^rev vanishes. Both differences are EO, so Lemma F.9.3 makes them zero'), p.F-63 (PDF p.81); X-edge contraction (∂_ij f)(x) = f(0,1,x) + f(1,0,x) from §F.8.1, p.F-56.

import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Function.Basic

namespace FullHolant.Supplement

theorem lemma_F_9_6_conj_rev_contractions {n : ℕ} (G : (Fin n → Bool) → ℂ) (contr : ((Fin n → Bool) → ℂ) → Fin n → Fin n → (Fin n → Bool) → ℂ)
    (hcontr : ∀ (H : (Fin n → Bool) → ℂ) (i j : Fin n) (x : Fin n → Bool),
      contr H i j x = H (Function.update (Function.update x i false) j true) +
        H (Function.update (Function.update x i true) j false)) :
    (∀ (i j : Fin n), i ≠ j → ∀ x,
      contr (fun y => (starRingEnd ℂ) (G y)) i j x = (starRingEnd ℂ) (contr G i j x)) ∧
    (∀ (i j : Fin n), i ≠ j → ∀ x,
      contr (fun y => G (fun k => !y k)) i j x = contr G i j (fun k => !x k)) ∧
    (∀ (i j : Fin n), i ≠ j →
      (∀ x, (starRingEnd ℂ) (contr G i j x) = contr G i j x) →
      (∀ x, contr G i j (fun k => !x k) = contr G i j x) →
      (∀ x, contr (fun y => G y - (starRingEnd ℂ) (G y)) i j x = 0) ∧
      (∀ x, contr (fun y => G y - G (fun k => !y k)) i j x = 0)) := by sorry

end FullHolant.Supplement
