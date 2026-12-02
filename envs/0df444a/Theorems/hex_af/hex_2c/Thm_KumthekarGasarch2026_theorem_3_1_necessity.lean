-- Prove2me | Theorems.hex_af.hex_2c.Thm_KumthekarGasarch2026_theorem_3_1_necessity
-- name    : KumthekarGasarch2026.theorem_3_1_necessity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:01:51.995354+00:00
-- url     : https://prove2.me/theorems/af2c6da8-1559-5baa-80f6-d44dc29d2a70
-- title:
--   Theorem 3.1, necessity: a forbidden odd difference forces a solution
-- statement:
--   Here $P:\mathbb N\to\mathbb N$ is strictly increasing with $P(1)=1$, and $h\ge2$ is such that $P(1),\dots,P(h-1)$ are odd and $P(h)$ is even, and $a\ge h$. If some $1\le j\le2a$ and odd $r$ with $0<r<P(h)-1$ satisfy $|P(j)-P(a+1)|=r$, then every 2-colouring of $[1,a(P(a+1)+P(h))]$ has a monochromatic solution of $x-y=aP(z)$.
-- source:
--   I. Kumthekar and W. Gasarch, Exact Rado Numbers for Polynomial Difference Equations, arXiv:2611.40205v1 (30 Nov 2026), https://arxiv.org/abs/2611.40205 pp. 5-8, Lemma 3.3 and proof of Theorem 3.1

import Definitions.hex_c9.hex_88.Def_KumthekarGasarch2026_Defs
import Mathlib

namespace KumthekarGasarch2026
theorem theorem_3_1_necessity {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1) {h : ℕ}
    (h2 : 2 ≤ h) (hha : h ≤ a) (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) (hev : P h % 2 = 0) {j r : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 2 * a)
    (hr0 : 0 < r) (hr : r + 1 < P h) (hrodd : r % 2 = 1)
    (hjr : P j + r = P (a + 1) ∨ P (a + 1) + r = P j) (f : ℕ → Bool) :
    HasMonoSol a P (a * (P (a + 1) + P h)) f := by sorry
end KumthekarGasarch2026
