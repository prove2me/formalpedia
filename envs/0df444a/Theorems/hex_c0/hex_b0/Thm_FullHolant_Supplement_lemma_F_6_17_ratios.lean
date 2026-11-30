-- Prove2me | Theorems.hex_c0.hex_b0.Thm_FullHolant_Supplement_lemma_F_6_17_ratios
-- name    : FullHolant.Supplement.lemma_F_6_17_ratios
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:05:39.009495+00:00
-- url     : https://prove2.me/theorems/c0b04d7b-994f-42f4-8a79-f8a88e51c43d
-- title:
--   Lemma F.6.17 (block ratios) — contraction keeps block ratios in $(-1)^{(|C|-2)/2}\mu_N$
-- statement:
--   Let $\mu_N = \{z \in \mathbb C : z^N = 1\}$. In the class $P_N$, a block $C$ of even size $|C| = 2m+2$ carries a ratio $r_C \in (-1)^{m}\mu_N$, i.e. $(-1)^{(|C|-2)/2}\mu_N$. Let $s \in \mu_N$ be the phase of the contraction kernel.
--
--   1. **Contraction inside one block.** If $r \in (-1)^m\mu_N$, then
--   $$-s\,r \in (-1)^{m+1}\mu_N \qquad\text{and}\qquad -r/s \in (-1)^{m+1}\mu_N .$$
--   Since $(-1)^{m+1} = (-1)^{m-1}$, these are the ratio classes of the shrunken block of size $|C|-2$.
--   2. **Contraction across two blocks.** If moreover $r' \in (-1)^n\mu_N$ is the ratio of a block $D$ with $|D| = 2n+2$, then for all signs $e, f \in \{1, -1\}$,
--   $$-s^{e}\, r\, r'^{\,f} \in (-1)^{m+n+1}\mu_N = (-1)^{(|C|+|D|-2)/2}\mu_N ,$$
--   the ratio class of the merged block $(C\setminus\{i\}) \,\dot\cup\, (D\setminus\{j\})$.
--
--   These are the phase identities showing that contracting two variables of a tensor in $P_N$ against a kernel $K^{\pm}(s)$ or its transpose keeps every block ratio in the class required by the definition of $P_N$.
--
--   **Formalization Note.** Membership $z \in (-1)^k\mu_N$ is written $((-1)^k z)^N = 1$. Item 2 uses integer powers $s^{\pm 1}$, $r'^{\pm 1}$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.17 ('When variables remain in C, its new block ratio is −s r_C or −r_C/s, and therefore belongs to (−1)^{(|C|−2)/2} µ_N ... Its ratio is one of −s^{±1} r_C r_D^{±1} ∈ (−1)^{(|C|+|D|−2)/2} µ_N'), p.F-41 (PDF p.59).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_17_ratios
    (N m : ℕ) (r s : ℂ) (hr : ((-1) ^ m * r) ^ N = 1) (hs : s ^ N = 1) :
    ((-1) ^ (m + 1) * (-s * r)) ^ N = 1 ∧ ((-1) ^ (m + 1) * (-r / s)) ^ N = 1 ∧
    (∀ (n : ℕ) (r' : ℂ), ((-1) ^ n * r') ^ N = 1 →
      ∀ e f : ℤ, (e = 1 ∨ e = -1) → (f = 1 ∨ f = -1) →
        ((-1) ^ (m + n + 1) * (-(s ^ e) * r * r' ^ f)) ^ N = 1) := by sorry

end FullHolant.Supplement
