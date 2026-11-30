-- Prove2me | Theorems.hex_c8.hex_c3.Thm_FullHolant_Supplement_lemma_F_9_13_two_occurrence_closures
-- name    : FullHolant.Supplement.lemma_F_9_13_two_occurrence_closures
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:24:02.766971+00:00
-- url     : https://prove2.me/theorems/c8c3e1d7-5a00-51e8-89c2-580b9b38fe6c
-- title:
--   Lemma F.9.13 (proof) — two disjoint $I$- or $Y$-occurrences are evaluated by $X$ closures of the residual gadget
-- statement:
--   Let $H(x_1,x_2,x_3,x_4)$ be a quaternary residual tensor: the boundary tensor left after removing two disjoint Bell vertices, attached at the variable pairs $12$ and $34$. Write $\langle A,B\rangle=\sum_xA(x)B(x)$ for the bilinear coefficient pairing (no conjugation), and $X_{ij}$, $I_{ij}$, $Y_{ij}$ for the binary $X$, $I$, $Y$ placed on the ordered pair $(i,j)$.
--   1. **Two $I$-occurrences.** If $H$ is EO, that is $H(x)=0$ unless $\mathrm{wt}(x)=2$, then
--   $$\langle H,I_{12}\otimes I_{34}\rangle=\tfrac12\langle H,X_{13}\otimes X_{24}\rangle+\tfrac12\langle H,X_{14}\otimes X_{23}\rangle-\tfrac12\langle H,X_{12}\otimes X_{34}\rangle .$$
--   2. **Two $Y$-occurrences.** For every $H$,
--   $$\langle H,Y_{12}\otimes Y_{34}\rangle=\langle H,X_{14}\otimes X_{23}\rangle-\langle H,X_{13}\otimes X_{24}\rangle .$$
--
--   Each pairing $\langle H,X_{ij}\otimes X_{kl}\rangle$ is the value of the instance obtained by closing the residual gadget with two $X$ edges. It is therefore a single $K$-Holant$(\mathcal F)$ oracle query. In the proof of Lemma F.9.13, every quaternary boundary tensor over $\mathcal F$ is EO by charge conservation, since all supported half-charges lie in $4\mathbb Z$. So two disjoint $I$-occurrences are evaluated by three $X$ closures with coefficients $\tfrac12,\tfrac12,-\tfrac12$, and two disjoint $Y$-occurrences by the difference of two closures. This is the core of the reductions (F.51) and (F.53).
--
--   **Formalization Note.** Tensors are functions of four `Fin 2` arguments, and the Bell binaries are $2\times2$ matrices `!![…]` with row index the first input.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.13, Equations (F.50)–(F.53) ('Thus three X closures, with respective coefficients 1/2, 1/2, −1/2, evaluate the desired contraction'; 'two disjoint Y-occurrences can be evaluated by the difference of two X closures of the residual gadget'), pp. F-67–F-68 (PDF pp. 85–86).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_9_13_two_occurrence_closures (H : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    ((∀ a b c d : Fin 2, a.val + b.val + c.val + d.val ≠ 2 → H a b c d = 0) →
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
          H a b c d * (!![(1 : ℂ), 0; 0, 1] a b * !![(1 : ℂ), 0; 0, 1] c d) =
        (1 / 2 : ℂ) * (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            H a b c d * (!![(0 : ℂ), 1; 1, 0] a c * !![(0 : ℂ), 1; 1, 0] b d)) +
        (1 / 2 : ℂ) * (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            H a b c d * (!![(0 : ℂ), 1; 1, 0] a d * !![(0 : ℂ), 1; 1, 0] b c)) -
        (1 / 2 : ℂ) * (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            H a b c d * (!![(0 : ℂ), 1; 1, 0] a b * !![(0 : ℂ), 1; 1, 0] c d))) ∧
    (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
          H a b c d * (!![(0 : ℂ), 1; -1, 0] a b * !![(0 : ℂ), 1; -1, 0] c d) =
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            H a b c d * (!![(0 : ℂ), 1; 1, 0] a d * !![(0 : ℂ), 1; 1, 0] b c)) -
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            H a b c d * (!![(0 : ℂ), 1; 1, 0] a c * !![(0 : ℂ), 1; 1, 0] b d))) := by sorry

end FullHolant.Supplement
