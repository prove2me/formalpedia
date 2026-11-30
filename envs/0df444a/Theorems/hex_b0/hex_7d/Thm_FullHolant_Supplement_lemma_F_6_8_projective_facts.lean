-- Prove2me | Theorems.hex_b0.hex_7d.Thm_FullHolant_Supplement_lemma_F_6_8_projective_facts
-- name    : FullHolant.Supplement.lemma_F_6_8_projective_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:19:24.820861+00:00
-- url     : https://prove2.me/theorems/b07dc288-07f9-488f-a06e-47d52f6ee626
-- title:
--   Theorem F.6.8 (projective facts) — the centralizer of $[Z]$, diagonal involutions, and $P^{-1}R(s)P = \mathrm{diag}(1,s)$
-- statement:
--   Let $Z = \operatorname{diag}(1,-1)$, $P = \begin{pmatrix}1&1\\1&-1\end{pmatrix}$ and $R(s) = \frac12\begin{pmatrix}1+s & 1-s\\ 1-s & 1+s\end{pmatrix}$.
--
--   1. **Centralizer of $[Z]$.** If $T = \begin{pmatrix}a&b\\c&d\end{pmatrix}$ is nonsingular and $TZ = \ell\, ZT$ for some scalar $\ell$ (so $[T]$ commutes with $[Z]$ in $\mathrm{PGL}_2(\mathbb C)$), then $T$ is diagonal ($b = c = 0$) or anti-diagonal ($a = d = 0$).
--   2. **Diagonal involutions.** If $p, q \ne 0$, $\operatorname{diag}(p,q)^2$ is scalar and $\operatorname{diag}(p,q)$ is not scalar, then $\operatorname{diag}(p,q) = p\,Z$. Thus $[Z]$ is the only nonidentity diagonal involution in $\mathrm{PGL}_2(\mathbb C)$.
--   3. **Walsh diagonalization.** For every $s \in \mathbb C$,
--   $$R(s)\,P = P\,\operatorname{diag}(1, s), \qquad\text{i.e.}\qquad P^{-1}R(s)P = \operatorname{diag}(1,s).$$
--
--   In the proof of Theorem F.6.8, items 1–2 turn an involution in the transfer group that commutes with $[Z]$ and differs from it into an anti-diagonal transfer. This yields a weighted equality. Item 3 shows that the odd cyclic and dihedral normal forms become diagonal in Walsh coordinates.
--
--   **Formalization Note.** Item 1 does not need nonsingularity beyond excluding the zero matrix; the hypothesis $ad - bc \ne 0$ is kept as in the source setting. Item 3 is stated without inverses as $R(s)P = P\operatorname{diag}(1,s)$, which is equivalent because $P$ is invertible.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Theorem F.6.8 ('For s ∈ Q̄, the displayed matrix family satisfies P^{-1}R(s)P = diag(1,s)') and its proof ('The projective centralizer of [Z] consists of the diagonal and anti-diagonal classes ... Because [Z] is the only nonidentity diagonal involution, u is anti-diagonal'), pp.F-30–F-31 (PDF pp.48–49).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_8_projective_facts :
    (∀ (a b c d l : ℂ), a * d - b * c ≠ 0 →
      !![a, b; c, d] * !![1, 0; 0, -1] = l • (!![1, 0; 0, -1] * !![a, b; c, d]) →
        (b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0)) ∧
    (∀ (p q c : ℂ), p ≠ 0 → q ≠ 0 →
      !![p, 0; 0, q] * !![p, 0; 0, q] = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) →
      (¬ ∃ e : ℂ, !![p, 0; 0, q] = e • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
        !![p, 0; 0, q] = p • !![1, 0; 0, -1]) ∧
    (∀ s : ℂ, ((1 / 2 : ℂ) • !![1 + s, 1 - s; 1 - s, 1 + s]) * !![1, 1; 1, -1] =
      !![1, 1; 1, -1] * !![1, 0; 0, s]) := by sorry

end FullHolant.Supplement
