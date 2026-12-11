-- Prove2me | Theorems.hex_7d.hex_16.Thm_IspL2_exists_multipliers
-- name    : IspL2.exists_multipliers
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T19:36:09.433908+00:00
-- url     : https://prove2.me/theorems/7d165a2a-5ec2-5f08-987d-56b614d1d50e
-- title:
--   Lemma 3.1 (multipliers) for the $\\ell^2$ invariant-subspace construction
-- statement:
--   **Lemma 3.1 (multipliers)** of the $\ell^2$ invariant-subspace construction.
--
--   For every $q \ge 0$ and every $r > 0$ there exist an integer $d$ with $2q \le d$ and $d \ge 1$, and
--   complex numbers $u_0, u_1, \ldots, u_d$ (the *multipliers*) such that
--
--   $$u_0 = -1, \qquad u_d = 1, \qquad |u_t| \le r \ \text{ for } 0 < t < d,$$
--
--   and the polynomial $\prod_{t=0}^{d} (1 - u_t X) - 1$ is divisible by $X^q$:
--
--   $$X^q \ \Big|\ \prod_{t=0}^{d} (1 - u_t X) \;-\; 1.$$
--
--   This is the arithmetic kernel of the construction: refining a block to $K^D$ with $D = d+1$ slots
--   uses the multipliers $u_t$ as the diagonal entries, the two endpoint values $\mp 1$ guarantee the
--   block property is inherited, the small interior multipliers make the new operator $\tau$-close to
--   the lifted old one, and the divisibility by $X^q$ makes the new operator a block (nilpotent of the
--   right rank with cyclic vector).
--
--   **Formalization Note** statement transcribed verbatim from `Minimal/Lemma1.lean` of the source
--   repository (namespace renamed); the proof there is about 300 lines of elementary polynomial algebra
--   over $\mathbb{C}$ (Taylor expansion of $\log$ at $1$, truncation, and pigeonhole-type estimates) and
--   is entirely self-contained Mathlib.
-- source:
--   Claude (Anthropic), A counterexample to the invariant subspace problem on l2, 2026, https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces, Minimal/Lemma1.lean, theorem exists_multipliers

import Mathlib
open Polynomial

namespace IspL2
theorem exists_multipliers (q : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ d : ℕ, 2 * q ≤ d ∧ 1 ≤ d ∧ ∃ u : Fin (d + 1) → ℂ, u 0 = -1 ∧ u (Fin.last d) = 1 ∧
      (∀ t, t ≠ 0 → t ≠ Fin.last d → ‖u t‖ ≤ r) ∧
      (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1 := by sorry
end IspL2
