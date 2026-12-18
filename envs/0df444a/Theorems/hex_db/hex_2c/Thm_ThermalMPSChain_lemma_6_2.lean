-- Prove2me | Theorems.hex_db.hex_2c.Thm_ThermalMPSChain_lemma_6_2
-- name    : ThermalMPSChain.lemma_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:48:13.779483+00:00
-- url     : https://prove2.me/theorems/db2cb543-ecb2-5433-aa64-8c37d87ef91f
-- title:
--   Lemma 6.2 — I + Y with Y Hermitian, |supp Y| ≤ ℓ, ‖Y‖ ≤ 4^{−ℓ} is a nonnegative stabilizer combination
-- statement:
--   On $n\ge1$ qubits, let $X=I+Y$ where $Y$ is Hermitian, $|\operatorname{supp}(Y)|\le\ell$ for an integer $0\le\ell\le n$ (any set of sites), and $\|Y\|\le4^{-\ell}$. Then $X$ is a nonnegative combination of stabilizer product states.
--
--   Differences from the source:
--   - encoding: |supp(·)| ≤ ℓ → the operator is supported on some set of at most ℓ sites; reason: the least support is contained in every supporting set, so the two conditions are equivalent
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Lemma 6.2, p. 15 (PDF p. 17)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Lemma 6.2 (Local perturbations of the identity are separable).**
arXiv:2602.13386v2, Lemma 6.2, p. 15.

On `n ≥ 1` qubits, let `X = I + Y` with `Y` Hermitian, `|supp(Y)| ≤ ℓ` for an integer
`0 ≤ ℓ ≤ n` (the support is any set of sites, not necessarily an interval) and `‖Y‖ ≤ 4^{-ℓ}`.
Then `X` is a nonnegative combination of stabilizer product states.

**Formalization Note.** `|supp(Y)| ≤ ℓ` is: `Y` is supported on some set of at most `ℓ` sites
(the least support is contained in every supporting set). -/
theorem lemma_6_2 (n : ℕ) (hn : 1 ≤ n) (ℓ : ℕ) (hℓ : ℓ ≤ n) (Y : Op n) (hY : Y.IsHermitian)
    (hsupp : ∃ S : Finset (Fin n), S.card ≤ ℓ ∧ IsSupportedOn Y ↑S)
    (hnorm : opNorm Y ≤ (1 / 4 : ℝ) ^ ℓ) :
    InStabCone (1 + Y) := by sorry

end ThermalMPSChain
