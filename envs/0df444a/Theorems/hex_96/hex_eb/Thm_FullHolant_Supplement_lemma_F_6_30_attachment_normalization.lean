-- Prove2me | Theorems.hex_96.hex_eb.Thm_FullHolant_Supplement_lemma_F_6_30_attachment_normalization
-- name    : FullHolant.Supplement.lemma_F_6_30_attachment_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:25:20.339644+00:00
-- url     : https://prove2.me/theorems/96ebee7c-f2e7-58f2-93d2-6537515f9cb6
-- title:
--   Lemma F.6.30 (attachment normalization) — $\tilde C_s(2Z)=2\kappa_s D(s)$ and $\tilde h_y=\tilde q_y\prod_i r_i^{y_i}$
-- statement:
--   Let $D(s) = \mathrm{diag}(1, s)$ and $Z = \mathrm{diag}(1, -1)$ be $2\times 2$ complex matrices. In Walsh coordinates an $X$-edge becomes the kernel $2Z$.
--
--   1. **One attachment.** For all $\kappa, s \in \mathbb C$,
--   $$\bigl(\kappa\, D(s)\, Z\bigr)\,(2Z) = 2\kappa\, D(s).$$
--   2. **Four attachments.** For every quaternary Walsh array $\tilde q : \{0,1\}^4 \to \mathbb C$, all $r_1, \dots, r_4 \in \mathbb C$ and all $y \in \{0,1\}^4$,
--   $$\sum_{a \in \{0,1\}^4} \tilde q_a \prod_{i=1}^4 D(r_i)_{a_i, y_i} = \tilde q_y \prod_{i=1}^4 r_i^{y_i}.$$
--
--   Lemma F.6.30 attaches a cyclic binary representative $C_{r_i}$, with Walsh matrix $\tilde C_{r_i} = \kappa_{r_i} D(r_i) Z$, to each variable $i$ of a quaternary $q$ through one $X$-edge. Item 1 shows that each attachment acts on its variable by $2\kappa_{r_i} D(r_i)$. Item 2 shows that the four diagonal actions multiply the Walsh coefficient $\tilde q_y$ by $\prod_i r_i^{y_i}$. Together they give the formula $\tilde h_y = \tilde q_y \prod_i r_i^{y_i}$ after division by $2^4 \prod_i \kappa_{r_i}$, which Theorem F.6.31 uses to rescale the Walsh coefficient pairs.
--
--   **Formalization Note.** Bits are `Fin 2`, and the matrices are written with `!![...]` notation. Item 2 states the contraction of the four tensor legs as an explicit four-fold sum.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.30 and its proof ('fix a gadget-realizable ordered binary representative C_s ... whose Walsh matrix is C̃_s = κ_s D(s) Z ... After division by 2^4 ∏ κ_{r_i}, the resulting output h satisfies h̃_y = q̃_y ∏_{i=1}^4 r_i^{y_i}. Proof. In Walsh coordinates an attachment acts by C̃_s(2Z) = 2κ_s D(s). Thus four attachments give the normalization 2^4 ∏ κ_{r_i}'), p.F-51 (PDF p.69); Z = (1,0,0,−1) from §F.5 (p.F-34), D(s) = diag(1,s), Walsh edge kernel 2Z from §F.4.5.

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace FullHolant.Supplement

theorem lemma_F_6_30_attachment_normalization :
    (∀ (κ s : ℂ),
      (κ • (!![1, 0; 0, s] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, (-1)]) *
          ((2 : ℂ) • !![1, 0; 0, (-1)]) =
        (2 * κ) • (!![1, 0; 0, s] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ (qt : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) (r₁ r₂ r₃ r₄ : ℂ) (y₁ y₂ y₃ y₄ : Fin 2),
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, qt a b c d *
          (!![1, 0; 0, r₁] : Matrix (Fin 2) (Fin 2) ℂ) a y₁ *
          (!![1, 0; 0, r₂] : Matrix (Fin 2) (Fin 2) ℂ) b y₂ *
          (!![1, 0; 0, r₃] : Matrix (Fin 2) (Fin 2) ℂ) c y₃ *
          (!![1, 0; 0, r₄] : Matrix (Fin 2) (Fin 2) ℂ) d y₄ =
        qt y₁ y₂ y₃ y₄ * (r₁ ^ y₁.val * r₂ ^ y₂.val * r₃ ^ y₃.val * r₄ ^ y₄.val)) := by sorry

end FullHolant.Supplement
