-- Prove2me | Theorems.hex_9e.hex_c0.Thm_FullHolant_Supplement_lemma_F_4_15_binary
-- name    : FullHolant.Supplement.lemma_F_4_15_binary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:22:21.734842+00:00
-- url     : https://prove2.me/theorems/9ec0b825-c9dc-5a16-b0cb-11a6613571f2
-- title:
--   Lemma F.4.15 (binary case) — a root-of-unity ratio gives projective ARS
-- statement:
--   Let $h = (0, a, b, 0)$ be a binary EO signature, i.e. $h(00) = h(11) = 0$, $h(01) = a$, $h(10) = b$, with $ab \neq 0$. Suppose the ratio $a/b$ is a root of unity: $(a/b)^k = 1$ for some $k \ge 1$. Then $h$ has **projective arrow-reversal symmetry**: there is a nonzero $c \in \mathbb{C}$ with
--
--   $$\frac{h(x)}{c} = \overline{\left(\frac{h(\bar x)}{c}\right)} \qquad \text{for all } x \in \{0,1\}^2,$$
--
--   where $\bar x$ is the bitwise complement.
--
--   This is the binary case of Lemma F.4.15 (projective ARS or hardness). In that proof the alternative, an infinite-order transfer $hX = \operatorname{diag}(a,b)$, leads to hardness through binary interpolation.
--
--   **Formalization Note.** The signature is given as a function on $\{0,1\}^2$ with $x_0$ the first variable, so $x = (1,0)$ has value $b$. Complex conjugation is `starRingEnd ℂ`. The algebraicity of $c$ is the separate first step of Lemma F.4.15, published as `lemma_F_4_15_algebraic_scalar`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.4.15, binary case ('Otherwise a/b is a root of unity, so |a| = |b| … the preceding scalar argument proves the required projective ARS conclusion'), p.F-21 (PDF p.39).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

/-- **Lemma F.4.15, binary case.** A binary EO signature `h = (0, a, b, 0)` with `ab ≠ 0` and
`a/b` a root of unity has projective arrow-reversal symmetry. -/
theorem lemma_F_4_15_binary (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (k : ℕ) (hk : 0 < k)
    (hroot : (a / b) ^ k = 1) (h : (Fin 2 → Bool) → ℂ)
    (hh : ∀ x, h x = if x 0 = x 1 then 0 else if x 0 then b else a) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, h x / c = (starRingEnd ℂ) (h (fun i => !x i) / c) := by sorry

end FullHolant.Supplement
