-- Prove2me | Theorems.hex_9e.hex_0b.Thm_ScatPoly_Inequiv_slope_powersum_eq
-- name    : ScatPoly.Inequiv.slope_powersum_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:08:46.779393+00:00
-- url     : https://prove2.me/theorems/9e0bfb52-1585-5b3f-808e-1683315f144b
-- title:
--   Equal quotient sets of additive maps have equal power sums
-- statement:
--   Let $F$ be a finite field of characteristic $p$ and let $f, g : F \to F$ be additive maps, i.e. $f(x+y) = f(x) + f(y)$ and $g(x+y)=g(x)+g(y)$ for all $x, y \in F$ (for instance $q$-polynomials $\sum_i \alpha_i x^{q^i}$ with $q$ a power of $p$). Suppose the two sets of quotients coincide:
--
--   $$\left\{ \frac{f(x)}{x} : x \in F^* \right\} = \left\{ \frac{g(x)}{x} : x \in F^* \right\}.$$
--
--   Then for every integer $m \ge 1$ the power sums over $F^*$ agree:
--
--   $$\sum_{x \in F^*} \left(\frac{f(x)}{x}\right)^{m} = \sum_{x \in F^*} \left(\frac{g(x)}{x}\right)^{m}.$$
--
--   This is the mechanism behind the coefficient identities of Lemma 2.2 (Csajbók–Marino–Polverino, cited on p. 5 of Longobardi–Marino–Trombetti–Zhou): the equality $L_f = L_g$ of linear sets of $\mathrm{PG}(1,q^n)$ is the equality of the quotient sets above, and evaluating the power sums for suitable exponents $m$ produces polynomial identities between the coefficients of $f$ and $g$.
--
--   **Formalization Note.** The sums are written over all of $F$; the term $x = 0$ contributes $0^m = 0$ because $m \ge 1$ (Lean's $y/0 = 0$).
-- source:
--   Csajbók–Marino–Polverino 2018 (J. Combin. Theory Ser. A 157), Lemma 3.6 / proof technique behind Lemma 2.2 of Longobardi–Marino–Trombetti–Zhou, arXiv:2102.08287v3, p. 5

import Mathlib

namespace ScatPoly.Inequiv

theorem slope_powersum_eq (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (f g : F → F) (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (hset : {y : F | ∃ x : F, x ≠ 0 ∧ y = f x / x} = {y : F | ∃ x : F, x ≠ 0 ∧ y = g x / x})
    (m : ℕ) (hm : 0 < m) :
    ∑ x : F, (f x / x) ^ m = ∑ x : F, (g x / x) ^ m := by sorry

end ScatPoly.Inequiv
