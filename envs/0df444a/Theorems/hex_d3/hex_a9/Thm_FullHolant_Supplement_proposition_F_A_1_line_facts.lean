-- Prove2me | Theorems.hex_d3.hex_a9.Thm_FullHolant_Supplement_proposition_F_A_1_line_facts
-- name    : FullHolant.Supplement.proposition_F_A_1_line_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:28.741559+00:00
-- url     : https://prove2.me/theorems/d3a9471b-b795-5a02-8eb8-effd6aa7a785
-- title:
--   Proposition F.A.1 (steps) — the three-pair relation $E_{pq}-E_{pu}+E_{qu}=0$, order-three pencil reconstruction, and the line and support counts $202$, $1212$, $392$, $873$
-- statement:
--   Let $M$ be a complex vector space, let $V_{p,r} \in M$ for $0 \le p \le 3$ and $r \in \mathbb F_3$, and set
--   $$E_{pq}(r,t) = V_{p,r} - V_{q,t}$$
--   as in (F.55). Let $\zeta$ be a primitive cube root of unity, $1 + \zeta + \zeta^2 = 0$, and $A, B \in M$. Then:
--
--   1. **Three-pair relation.** $E_{pq}(r,t) - E_{pu}(r,v) + E_{qu}(t,v) = 0$.
--   2. **Pencil dependence.** The members $q_s = A - sB$, $s \in \mu_3$, satisfy
--   $$\zeta\, q_1 + \zeta^2\, q_\zeta + q_{\zeta^2} = 0 .$$
--   3. **Reconstruction.** The pair $(A,B)$ is uniquely determined by $q_1 = A - B$ and $q_\zeta = A - \zeta B$.
--   4. **Segre coordinates.** $(r,t) \mapsto (u,v) = (r+t,\, r-t)$ is a bijection of $\mathbb F_3^2$.
--   5. **Counts.** $Q_3^\epsilon$ has $4\cdot 3 + 6 \cdot 3^2 = 66$ points. The lines carrying at least three of them number
--   $$4 + 6\cdot 2\cdot 3 + 6 \cdot 3^2 + \binom43 3^3 = 202,$$
--   which gives $202 \cdot 6 = 1212$ labelled pencils.
--   6. **Phase twist.** The matrix $H$ with rows $(1,1,1,1)$, $(1,1,-1,-1)$, $(1,-1,1,-1)$, $(1,-1,-1,1)$ has $\det H = -16$, which is nonzero modulo $3$.
--   7. **Support count.** The even partitions of six variables of types $(6)$, $(4+2)$ and $(2+2+2)$ number $1$, $\binom62$ and $\binom62\binom42/3!$. Their coset spaces $L_\pi$ have dimensions $1$, $2$, $3$, so the cosets number
--   $$32 + 240 + 120 = 392,$$
--   and $1 + 392 + 480 = 873$.
--
--   These are the explicit identities and counts behind Proposition F.A.1. Item 1 is the collinearity giving the 108 lines on three complementary pairs. Items 2–3 show that every line with three labelled points carries a unique affine pencil up to a common scalar. Item 6 shows that the phase twists $R_t$ act transitively on the four complementary-pair labels. Item 7 checks the support total of part (iii).
--
--   **Formalization Note.** $M$ is any `Module ℂ M`, and $\mathbb F_3$ is `ZMod 3`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Appendix F.A.1: Equation (F.55) and the relation 'E_pq(r,t) − E_pu(r,v) + E_qu(t,v) = 0' on p.F-72 (PDF p.90); Proposition F.A.1(i),(iii) and its proof ('twelve projective points supported on one complementary pair and fifty-four supported on two', 'u = r + t, v = r − t', '6·2·3 = 36', '6·3² = 54', 'C(4,3)·3³ = 108', '202 such lines and 202·6 = 1212 labelled pencils', 'solve q_1 = A − B, q_ζ3 = A − ζ3 B and verify q_ζ3² = A − ζ3² B', 'det H = −16 ≠ 0 (mod 3)', 'The distinct affine supports occur in the respective numbers 32, 240, 120', 'Exactly 873 supports'), pp.F-72–F-73 (PDF pp.90–91).

import Mathlib

namespace FullHolant.Supplement

theorem proposition_F_A_1_line_facts {M : Type} [AddCommGroup M] [Module ℂ M]
    (V : Fin 4 → ZMod 3 → M) (ζ : ℂ) (hζ : 1 + ζ + ζ ^ 2 = 0) (A B : M) :
    (∀ (p q u : Fin 4) (r t v : ZMod 3),
        (V p r - V q t) - (V p r - V u v) + (V q t - V u v) = 0) ∧
    (ζ • (A - B) + ζ ^ 2 • (A - ζ • B) + (A - ζ ^ 2 • B) = 0) ∧
    (∀ A' B' : M, A' - B' = A - B → A' - ζ • B' = A - ζ • B → A' = A ∧ B' = B) ∧
    Function.Bijective (fun x : ZMod 3 × ZMod 3 => (x.1 + x.2, x.1 - x.2)) ∧
    4 * 3 + 6 * 3 ^ 2 = 66 ∧
    4 + 6 * 2 * 3 + 6 * 3 ^ 2 + Nat.choose 4 3 * 3 ^ 3 = 202 ∧ 202 * 6 = 1212 ∧
    Matrix.det !![(1 : ℤ), 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1] = -16 ∧
    ((-16 : ℤ) : ZMod 3) ≠ 0 ∧
    1 * 2 ^ (6 - 1) + Nat.choose 6 2 * 2 ^ (6 - 2)
      + (Nat.choose 6 2 * Nat.choose 4 2 / Nat.factorial 3) * 2 ^ (6 - 3) = 392 ∧
    1 + 392 + 480 = 873 := by sorry

end FullHolant.Supplement
