-- Prove2me | Theorems.hex_83.hex_59.Thm_ManyBodyChirality_theorem_6
-- name    : ManyBodyChirality.theorem_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:28.635517+00:00
-- url     : https://prove2.me/theorems/83590d73-34df-5626-a709-707e28c92383
-- title:
--   Theorem 6 — $\mathbb Z_d^{(1)}\boxtimes\mathbb Z_d^{(1)}$ is mirror invariant for odd $d$
-- statement:
--   For every odd $d$, the stacked theory $\mathbb Z_d^{(1)}\boxtimes\mathbb Z_d^{(1)}$ (fusion group $\mathbb Z_d\times\mathbb Z_d$, spins $\theta(x_1,x_2)=\omega^{x_1^2+x_2^2}$) is mirror invariant:
--   $$\mathcal A_d^{(1)}\boxtimes\mathcal A_d^{(1)}\simeq\big(\mathcal A_d^{(1)}\boxtimes\mathcal A_d^{(1)}\big)^* .$$
--
--   Two copies of a chiral $\mathbb Z_d^{(1)}$ theory with odd $d$ thus always form a non-chiral theory.
--
--   Differences from the source: none.
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 67, Theorem 6

import Mathlib
import Definitions.hex_aa.hex_d3.Def_ManyBodyChirality_AnyonTheory

open Matrix

namespace ManyBodyChirality

/-- **Theorem 6 (Stacking odd d)** (arXiv:2606.20472v1, p. 67). For odd `d`, the
`ℤ_d^{(1)} ⊠ ℤ_d^{(1)}` anyon theory is mirror invariant. -/
theorem theorem_6 (d : ℕ) (hd : Odd d) :
    (AnyonTheory.tensor (Zkd d 1) (Zkd d 1)).MirrorInvariant := by sorry

end ManyBodyChirality
