-- Prove2me | Theorems.hex_7e.hex_64.Thm_FullHolant_Supplement_lemma_F_6_20_supports
-- name    : FullHolant.Supplement.lemma_F_6_20_supports
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:33:43.981452+00:00
-- url     : https://prove2.me/theorems/7e641c53-1590-5db8-835f-527526c38371
-- title:
--   Lemma F.6.20 (support step) — supports of three tensors on a line
-- statement:
--   Let $T_0, T_1, T_2 : \Omega \to \mathbb{C}$ be three tensors on a finite index set $\Omega$ (for instance $\Omega = \{0,1\}^m$) satisfying a linear relation with all coefficients nonzero:
--
--   $$c_0 T_0 + c_1 T_1 + c_2 T_2 = 0, \qquad c_0 c_1 c_2 \neq 0 .$$
--
--   Write $S_k = \operatorname{supp} T_k$. Then:
--
--   1. no point of $\Omega$ belongs to exactly one support: if $T_k(x) \neq 0$, then $T_l(x) \neq 0$ for some $l \neq k$;
--   2. if two supports coincide, $S_a = S_b$, then the third is contained in them, $S_d \subseteq S_a$;
--   3. if moreover $|S_d| = |S_a|$, then all three supports coincide.
--
--   In Lemma F.6.20 the three tensors are tensor products of nonsingular diagonal or anti-diagonal binaries, whose supports are matching cosets of the same size $2^{m/2}$. So two equal supports force all three to be equal, which is the single-Segre-ruling case of that lemma.
--
--   **Formalization Note.** The tensors are indexed by `Fin 3`, and supports are written as `Finset.univ.filter (T k · ≠ 0)`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.20, first three sentences ('No point can belong to just one support. If two supports coincide, the third is contained in them and has the same cardinality, so all coincide'), p.F-44 (PDF p.62).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

/-- **Proof of Lemma F.6.20, support step.** For three tensors satisfying a linear relation with
all coefficients nonzero, no point lies in exactly one support; if two supports coincide, the third
is contained in them, and equals them when it has the same cardinality. -/
theorem lemma_F_6_20_supports {α : Type} [Fintype α] [DecidableEq α] (T : Fin 3 → α → ℂ) (c : Fin 3 → ℂ)
    (hc : ∀ k, c k ≠ 0) (hrel : ∀ x, c 0 * T 0 x + c 1 * T 1 x + c 2 * T 2 x = 0) :
    (∀ x, ∀ k : Fin 3, T k x ≠ 0 → ∃ l, l ≠ k ∧ T l x ≠ 0) ∧
    (∀ a b d : Fin 3, a ≠ b → a ≠ d → b ≠ d →
      (Finset.univ.filter fun x => T a x ≠ 0) = (Finset.univ.filter fun x => T b x ≠ 0) →
      (Finset.univ.filter fun x => T d x ≠ 0) ⊆ (Finset.univ.filter fun x => T a x ≠ 0) ∧
      ((Finset.univ.filter fun x => T d x ≠ 0).card =
          (Finset.univ.filter fun x => T a x ≠ 0).card →
        (Finset.univ.filter fun x => T d x ≠ 0) = (Finset.univ.filter fun x => T a x ≠ 0))) := by sorry

end FullHolant.Supplement
