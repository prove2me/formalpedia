-- Prove2me | Theorems.hex_d5.hex_c4.Thm_FullHolant_Supplement_lemma_F_6_25_unary_factor
-- name    : FullHolant.Supplement.lemma_F_6_25_unary_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:22:11.755042+00:00
-- url     : https://prove2.me/theorems/d5c4b210-aaf7-5ba6-b082-fe1ca8c5c5a4
-- title:
--   Lemma F.6.25 (proof) — in the $2+1$ and $2+2$ cases, $\partial^{K_+(s)}_{13}\tilde f=u_s(x_2)\,h(x_2,y)$ with a nowhere-zero unary $u_s$
-- statement:
--   Let $F:\{0,1\}^n\to\mathbb C$, and let $a,b,m$ be distinct variables. Suppose $m$ is joined in $Z^{\mathrm{cyc}}_f$ to both $a$ and $b$, that is, every supported string satisfies
--   $$x_a\ne x_m,\qquad x_b\ne x_m .$$
--   For a phase $s$ write the $(a,b)$ phase contraction (Equation (F.26)) as $c^s_{ab}(x)=F(x_{a,b\leftarrow0})-s\,F(x_{a,b\leftarrow1})$. Then:
--
--   1. **(unique lift)** for every $s$ and every string $x$,
--   $$c^s_{ab}(x)=u_s(x_m)\,h(x),\qquad h(x)=F\bigl(x_{a,b\leftarrow 1-x_m}\bigr),\qquad u_s(0)=-s,\ u_s(1)=1;$$
--   2. **(nonvanishing)** if $s\ne0$, the contraction $c^s_{ab}$ is not identically zero if and only if $F$ is not identically zero.
--
--   In the proof of Lemma F.6.25, $a,b$ are the size-two color class $\{1,3\}$ and $m=2$ lies in the opposite class, in either the $2+1$ or the $2+2$ shape. The formula shows that every $(1,3)$ contraction is a nowhere-zero unary on variable $2$ times a phase-independent tensor $h$. Dividing out $u_s$ only modifies the matching factor at variable $2$, which leads to a quaternary CP factor and contradicts irreducibility for $n\ge6$.
--
--   **Formalization Note.** $F$ stands for the Walsh tensor $\tilde f$. Residual strings are represented by full strings $x$ whose coordinates $a,b$ are overwritten, and $h(x)$ is the value at the unique supported lift $x_a=x_b=1-x_m$. Bits are Booleans, with $1-x_m$ written as negation.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.25 ('Thus only 2 + 1 and 2 + 2 remain. Label the size-two color {1, 3} and the other {2} or {2, 4}. In a (1, 3) contraction the forced equations give the unique lift x_1 = x_3 = 1 − x_2. Put h(x_2, y) = f̃(1 − x_2, x_2, 1 − x_2, y) ... Then (∂^{K+(s)}_{13} f̃)(x_2, y) = u_s(x_2) h(x_2, y), u_s(0) = −s, u_s(1) = 1. Every contraction is nonzero and equals a nowhere-zero unary u_s times h.'), p.F-48 (PDF p.66); contraction formula (F.26), p.F-47 (PDF p.65).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_25_unary_factor {n : ℕ} (f : (Fin n → Bool) → ℂ) (a b m : Fin n) (hab : a ≠ b)
    (ham : a ≠ m) (hbm : b ≠ m)
    (hZ : ∀ x, f x ≠ 0 → x a ≠ x m ∧ x b ≠ x m) :
    (∀ (s : ℂ) (x : Fin n → Bool),
      f (Function.update (Function.update x a false) b false) -
          s * f (Function.update (Function.update x a true) b true) =
        (if x m then 1 else -s) *
          f (Function.update (Function.update x a (!x m)) b (!x m))) ∧
    (∀ s : ℂ, s ≠ 0 →
      ((∃ x : Fin n → Bool, f (Function.update (Function.update x a false) b false) -
          s * f (Function.update (Function.update x a true) b true) ≠ 0) ↔
        ∃ x : Fin n → Bool, f x ≠ 0)) := by sorry

end FullHolant.Supplement
