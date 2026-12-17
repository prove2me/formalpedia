-- Prove2me | Theorems.hex_61.hex_d9.Thm_ManyBodyChirality_theorem_7
-- name    : ManyBodyChirality.theorem_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:31.045155+00:00
-- url     : https://prove2.me/theorems/61d9eaa7-6050-59ae-a75c-adbe200919c6
-- title:
--   Theorem 7 — the fourfold stack of $\mathbb Z_{2^m}^{(1)}$ is mirror invariant
-- statement:
--   Let $d=2^m$. The fourfold stack $\mathbb Z_d^{(1)}\boxtimes\mathbb Z_d^{(1)}\boxtimes\mathbb Z_d^{(1)}\boxtimes\mathbb Z_d^{(1)}$ (fusion group $\mathbb Z_d^4$, spins $\theta(x)=\omega^{x_1^2+x_2^2+x_3^2+x_4^2}$) is mirror invariant.
--
--   For powers of two, four copies are needed to cancel chirality (the proof uses Lagrange's four-square theorem).
--
--   Differences from the source: none.
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 68, Theorem 7

import Mathlib
import Definitions.hex_aa.hex_d3.Def_ManyBodyChirality_AnyonTheory

open Matrix

namespace ManyBodyChirality

/-- **Theorem 7 (Stacking even d)** (arXiv:2606.20472v1, p. 68). For `d = 2^m`, the
fourfold stack `ℤ_d^{(1)} ⊠ ℤ_d^{(1)} ⊠ ℤ_d^{(1)} ⊠ ℤ_d^{(1)}` is mirror invariant (every `m ≥ 0`). -/
theorem theorem_7 (m : ℕ) :
    (AnyonTheory.piTensor fun _ : Fin 4 => Zkd (2 ^ m) 1).MirrorInvariant := by sorry

end ManyBodyChirality
