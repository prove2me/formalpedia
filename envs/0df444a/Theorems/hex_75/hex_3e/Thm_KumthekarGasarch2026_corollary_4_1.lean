-- Prove2me | Theorems.hex_75.hex_3e.Thm_KumthekarGasarch2026_corollary_4_1
-- name    : KumthekarGasarch2026.corollary_4_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:02:24.974188+00:00
-- url     : https://prove2.me/theorems/753e494f-f5ec-57ed-9206-0887bfed87c1
-- title:
--   Corollary 4.1: increasing gaps give the range condition
-- statement:
--   Let $P:\mathbb N\to\mathbb N$ be strictly increasing with $P(1)=1$ and strictly increasing gaps, $P(n+2)-P(n+1)>P(n+1)-P(n)$ for $n\ge1$. Then $P(2a+1)\ge P(a+1)+P(h)$ for all $2\le h\le a$.
-- source:
--   I. Kumthekar and W. Gasarch, Exact Rado Numbers for Polynomial Difference Equations, arXiv:2611.40205v1 (30 Nov 2026), https://arxiv.org/abs/2611.40205 p. 10, Corollary 4.1

import Definitions.hex_c9.hex_88.Def_KumthekarGasarch2026_Defs
import Mathlib

namespace KumthekarGasarch2026
theorem corollary_4_1 {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1)
    (hgap : ∀ n, 1 ≤ n → P (n + 1) + P (n + 1) < P (n + 2) + P n) {h : ℕ} (h2 : 2 ≤ h)
    (hha : h ≤ a) : P (a + 1) + P h ≤ P (2 * a + 1) := by sorry
end KumthekarGasarch2026
