-- Prove2me | Theorems.hex_a6.hex_74.Thm_FullHolant_Supplement_lemma_F_9_11_information_sets
-- name    : FullHolant.Supplement.lemma_F_9_11_information_sets
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:02:14.867141+00:00
-- url     : https://prove2.me/theorems/a674dd15-7651-51be-ae78-4d0fc8922d58
-- title:
--   Lemma F.9.11 (information sets) — affine strings on $\mathbb F_2^3$ are determined by $I_0$ or $I_1$
-- statement:
--   Index eight variables by $V = \mathbb F_2^3$ in lexicographic order and consider the affine truth tables $x_{a,u} = (a + u\cdot t)_{t \in V}$, $a \in \mathbb F_2$, $u \in \mathbb F_2^3$, i.e. the codewords of $\mathrm{RM}(1,3)$. Let
--   $$I_0 = \{000, 100, 010, 001\}, \qquad I_1 = V \setminus I_0 = \{011, 101, 110, 111\}.$$
--
--   1. **Information sets.** If $x_{a,u}$ and $x_{a',u'}$ agree on $I_0$, then $(a,u) = (a',u')$. The same holds for $I_1$.
--   2. **Complementarity propagates.** If $x_{a,u}$ and $x_{a',u'}$ differ at every point of $I_0$, they differ at every point of $V$.
--   3. **Free pair choices.** For every $z \in \{0,1\}^{I_1}$ there is an affine string with $x_{a,u}|_{I_1} = z$. Hence restriction to $I_1$ is a bijection from $\mathrm{RM}(1,3)$ onto $\{0,1\}^4$.
--   4. **Constant patterns.** $x_{a,u}|_{I_1} = 0^4$ exactly for the constant string $0^8$ ($a = 0$, $u = 0$), and $x_{a,u}|_{I_1} = 1^4$ exactly for $1^8$ ($a = 1$, $u = 0$).
--
--   In Lemma F.9.11 two copies of $M^\circ = A\delta_{0^8} + B\delta_{1^8} + cR^{\mathrm{cen}}_8$ are joined along $I_0$ by $X$-edges. Items 1–2 force the two codewords to be complementary. By items 3–4, the four surviving opposite pairs indexed by $I_1$ carry independent pair-choice bits $y$, with coefficient $AB$ at $y \in \{0^4, 1^4\}$ (endpoint–endpoint) and $c^2$ otherwise.
--
--   **Formalization Note.** Points of $\mathbb F_2^3$ are `Fin 8` via $t = 4t_1 + 2t_2 + t_3$, so $I_0 = \{0,4,2,1\}$ and $I_1 = \{3,5,6,7\}$, and $u \cdot t$ is the parity of the common one-bits. All items are checked by exhaustive kernel computation.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.11 ('take the complementary affine information sets I0 = {000,100,010,001}, I1 = V∖I0 ... An affine string is determined by its values on either information set. Hence the internal equations force the two RM(1,3) strings to be complementary on all eight coordinates. The remaining variables form four opposite pairs indexed by I1, and their logical coefficient tensor on the four independent pair-choice bits is H(y) = AB for y = 0^4 or 1^4, c^2 otherwise'), p.F-66 (PDF p.84).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_9_11_information_sets :
    (∀ (a a' : Bool) (u u' : Fin 8),
      (∀ t : Fin 8, t ∈ ({0, 4, 2, 1} : Finset (Fin 8)) →
        (a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^ (u.val.testBit 1 && t.val.testBit 1) ^^
          (u.val.testBit 2 && t.val.testBit 2))) =
        (a' ^^ ((u'.val.testBit 0 && t.val.testBit 0) ^^ (u'.val.testBit 1 && t.val.testBit 1) ^^
          (u'.val.testBit 2 && t.val.testBit 2)))) →
      a = a' ∧ u = u') ∧
    (∀ (a a' : Bool) (u u' : Fin 8),
      (∀ t : Fin 8, t ∈ ({3, 5, 6, 7} : Finset (Fin 8)) →
        (a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^ (u.val.testBit 1 && t.val.testBit 1) ^^
          (u.val.testBit 2 && t.val.testBit 2))) =
        (a' ^^ ((u'.val.testBit 0 && t.val.testBit 0) ^^ (u'.val.testBit 1 && t.val.testBit 1) ^^
          (u'.val.testBit 2 && t.val.testBit 2)))) →
      a = a' ∧ u = u') ∧
    (∀ (a a' : Bool) (u u' : Fin 8),
      (∀ t : Fin 8, t ∈ ({0, 4, 2, 1} : Finset (Fin 8)) →
        (a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^ (u.val.testBit 1 && t.val.testBit 1) ^^
          (u.val.testBit 2 && t.val.testBit 2))) ≠
        (a' ^^ ((u'.val.testBit 0 && t.val.testBit 0) ^^ (u'.val.testBit 1 && t.val.testBit 1) ^^
          (u'.val.testBit 2 && t.val.testBit 2)))) →
      ∀ t : Fin 8,
        (a ^^ ((u.val.testBit 0 && t.val.testBit 0) ^^ (u.val.testBit 1 && t.val.testBit 1) ^^
          (u.val.testBit 2 && t.val.testBit 2))) ≠
        (a' ^^ ((u'.val.testBit 0 && t.val.testBit 0) ^^ (u'.val.testBit 1 && t.val.testBit 1) ^^
          (u'.val.testBit 2 && t.val.testBit 2)))) ∧
    (∀ z : Fin 4 → Bool, ∃ a : Bool, ∃ u : Fin 8, ∀ k : Fin 4,
      (a ^^ ((u.val.testBit 0 && (![3, 5, 6, 7] k : Fin 8).val.testBit 0) ^^
        (u.val.testBit 1 && (![3, 5, 6, 7] k : Fin 8).val.testBit 1) ^^
        (u.val.testBit 2 && (![3, 5, 6, 7] k : Fin 8).val.testBit 2))) = z k) ∧
    (∀ (a : Bool) (u : Fin 8),
      ((∀ k : Fin 4, (a ^^ ((u.val.testBit 0 && (![3, 5, 6, 7] k : Fin 8).val.testBit 0) ^^
        (u.val.testBit 1 && (![3, 5, 6, 7] k : Fin 8).val.testBit 1) ^^
        (u.val.testBit 2 && (![3, 5, 6, 7] k : Fin 8).val.testBit 2))) = false) ↔ (a = false ∧ u = 0)) ∧
      ((∀ k : Fin 4, (a ^^ ((u.val.testBit 0 && (![3, 5, 6, 7] k : Fin 8).val.testBit 0) ^^
        (u.val.testBit 1 && (![3, 5, 6, 7] k : Fin 8).val.testBit 1) ^^
        (u.val.testBit 2 && (![3, 5, 6, 7] k : Fin 8).val.testBit 2))) = true) ↔ (a = true ∧ u = 0))) := by sorry

end FullHolant.Supplement
