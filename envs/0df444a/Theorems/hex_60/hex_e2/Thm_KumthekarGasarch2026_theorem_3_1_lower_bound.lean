-- Prove2me | Theorems.hex_60.hex_e2.Thm_KumthekarGasarch2026_theorem_3_1_lower_bound
-- name    : KumthekarGasarch2026.theorem_3_1_lower_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:02:03.762053+00:00
-- url     : https://prove2.me/theorems/60e20d27-76cf-55a3-bb49-387ba68bb19d
-- title:
--   Theorem 3.1, sufficiency: the block colouring
-- statement:
--   Here $P:\mathbb N\to\mathbb N$ is strictly increasing with $P(1)=1$, and $h\ge2$ is such that $P(1),\dots,P(h-1)$ are odd and $P(h)$ is even, $a\ge h$, and (3) $P(2a+1)\ge P(a+1)+P(h)$. If no $1\le j\le 2a$ has $|P(j)-P(a+1)|$ odd with $0<|P(j)-P(a+1)|<P(h)-1$, then some 2-colouring of $[1,a(P(a+1)+P(h))]$ has no monochromatic solution of $x-y=aP(z)$.
-- source:
--   I. Kumthekar and W. Gasarch, Exact Rado Numbers for Polynomial Difference Equations, arXiv:2611.40205v1 (30 Nov 2026), https://arxiv.org/abs/2611.40205 pp. 6-8, proof of Theorem 3.1 (Figure 3 colouring)

import Definitions.hex_c9.hex_88.Def_KumthekarGasarch2026_Defs
import Mathlib

namespace KumthekarGasarch2026
theorem theorem_3_1_lower_bound {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1) {h : ℕ}
    (h2 : 2 ≤ h) (hha : h ≤ a) (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) (hev : P h % 2 = 0)
    (h3 : P (a + 1) + P h ≤ P (2 * a + 1))
    (h5 : ∀ j, 1 ≤ j → j ≤ 2 * a → ∀ r, 0 < r → r + 1 < P h → r % 2 = 1 →
        P j + r ≠ P (a + 1) ∧ P (a + 1) + r ≠ P j) :
    ∃ f : ℕ → Bool, ¬ HasMonoSol a P (a * (P (a + 1) + P h)) f := by sorry
end KumthekarGasarch2026
