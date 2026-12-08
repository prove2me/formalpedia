-- Prove2me | Theorems.hex_82.hex_39.Thm_AntisymEnt_theorem_2
-- name    : AntisymEnt.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:29.747005+00:00
-- url     : https://prove2.me/theorems/8239ad25-4dad-5ec5-9ad3-8d3a125e6f8c
-- title:
--   Theorem 2 — the entanglement cost of $\alpha_d$ is at least $\log_2(4/3)$ for every $d\ge2$
-- statement:
--   For every $d\ge2$, the antisymmetric state $\alpha_d=\frac{2}{d(d-1)}P_\wedge$ on $\mathbb C^d\otimes\mathbb C^d$ satisfies
--   $$E_C(\alpha_d)\ge\log_2\tfrac43\approx0.415,$$
--   where $E_C$ is the entanglement cost of Eq. (2): the optimal rate $m/n$ of ebits needed to produce $\rho^{\otimes n}$ by LOCC within trace distance $\varepsilon$, as $n\to\infty$ and then $\varepsilon\to0$.
--
--   Differences from the source:
--   - reading: lim_{n→∞} in Eq. (2) → liminf_{n→∞} (E_C⁻); reason: the paper does not show that the limit exists; liminf is the smaller value, so a lower bound on E_C⁻ is the strongest form of a lower bound on E_C
--   - encoding: lim_{ε→0} in Eq. (2) → supremum over ε > 0; reason: the inner quantity is non-increasing in ε, so the limit is this supremum
--   - reading: LOCC maps implemented by "a multi-round protocol" of local operations and classical communication (p. 1) → finite-round LOCC: compositions of one-way rounds (a local instrument for one party in Kraus form, its outcome sent, a channel for the other party depending on it) through arbitrary finite intermediate systems; reason: the paper does not fix the number of rounds; every protocol it uses has finitely many rounds, and with the ε-slack of (2)-(3) the finite-round class gives the same rates as its closure
--   - encoding: α_d for an unspecified d → d ≥ 2; reason: α_d = (2/(d(d−1)))P_∧ is defined (nonzero antisymmetric subspace) exactly for d ≥ 2; this only excludes undefined cases
--   - encoding: real-valued measures, possibly +∞ → values in [0, ∞] (ℝ≥0∞); real bounds enter through ENNReal.ofReal; reason: every real bound compared is nonnegative, so ofReal changes no value
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Theorem 2, p. 3

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_24.hex_97.Def_AntisymEnt_LOCC
import Definitions.hex_2c.hex_86.Def_AntisymEnt_Operational

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Theorem 2** (arXiv:0910.4151v5, p. 3). For every `d ≥ 2`, the entanglement cost of the
antisymmetric state is at least `log₂(4/3) ≈ 0.415`: `log₂(4/3) ≤ E_C(α_d)`. Here `E_C` is the
operational cost of Eq. (2) (finite-round LOCC, unhalved trace norm), in its `liminf`-in-`n` form
`E_C⁻` (the smaller of the two readings of `lim_{n→∞}`), with the `ε → 0` limit as the supremum
over `ε > 0`. -/
theorem theorem_2 (d : ℕ) (hd : 2 ≤ d) :
    ENNReal.ofReal (Real.logb 2 (4 / 3)) ≤ entCostLower (alphaState d) := by sorry

end AntisymEnt
