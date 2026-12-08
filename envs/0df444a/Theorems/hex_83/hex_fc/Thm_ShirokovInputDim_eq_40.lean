-- Prove2me | Theorems.hex_83.hex_fc.Thm_ShirokovInputDim_eq_40
-- name    : ShirokovInputDim.eq_40
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:24.934834+00:00
-- url     : https://prove2.me/theorems/83fc9202-a8d7-58a6-874c-9be4a55bd52f
-- title:
--   Eq. (40) — $\|V_{1/2-x}-V_{1/2}\|=\sqrt{2-\sqrt{1-2x}-\sqrt{1+2x}}$ (corrected: $=x+o(x)$ only as $x\to0^+$, $=|x|+o(x)$ as $x\to0$)
-- statement:
--   Let $V_p$ be the Stinespring isometry of the erasure channel $\Phi_p$ from $\mathbb C^d$, $d\ge1$, into $H_B\otimes H_E$, where $H_B=H_E=\mathbb C^d\oplus\mathbb C\psi$. Then for every $x\in[-\tfrac12,\tfrac12]$
--   $$\|V_{1/2-x}-V_{1/2}\|=\sqrt{2-\sqrt{1-2x}-\sqrt{1+2x}}\qquad\text{(operator norm).}$$
--   Moreover $\|V_{1/2-x}-V_{1/2}\|=x+o(x)$ as $x\to0^+$, and $\|V_{1/2-x}-V_{1/2}\|=|x|+o(x)$ as $x\to0$.
--
--   Differences from the source:
--   - correction: ‖V_{1/2−x} − V_{1/2}‖ = x + o(x) (x → 0) (printed two-sided) → = x + o(x) as x → 0⁺ (=o[𝓝[≥] 0]) and = |x| + o(x) as x → 0 (=o[𝓝 0]); reason: the exact value √(2 − √(1−2x) − √(1+2x)) = |x| + O(x²) is even in x; for x < 0 the norm is −x + o(x), so (norm − x)/x → −2, a counterexample to the two-sided claim; the paper only uses x > 0 (Φ_{1/2−x} has the larger capacity, C̄(Φ_{1/2−x}) − C̄(Φ_{1/2}) = x log d on p. 17), which the one-sided clause states; evidence in DISPROOF.md
--   - reading: x unrestricted in (40) → the identity for x ∈ [−1/2, 1/2]; reason: V_p is defined for p = 1/2 − x ∈ [0, 1] (p. 16)
--   - encoding: ℂ^d, H_B = H_E = ℂ^d ⊕ ℂψ, H_B ⊗ H_E → ℓ²(Fin d), ℓ²(Option (Fin d)) with none labelling ψ, ℓ²(Option (Fin d) × Option (Fin d)); d ≥ 1; reason: the same spaces; the paper's A is d-dimensional with d ≥ 1
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Eq. (40), p. 16

import Mathlib
import Definitions.hex_a6.hex_dd.Def_ShirokovInputDim_Capacities

open Filter Asymptotics
open scoped Topology

namespace ShirokovInputDim

/-- Eq. (40) (arXiv:1604.00568v1, p. 16), corrected in its asymptotic part. For the Stinespring
isometries `V_p` of the erasure channels `Φ_p` from `ℂ^d` (`d ≥ 1`) and every `x ∈ [−1/2, 1/2]`
(so that `p = 1/2 − x ∈ [0, 1]`),
`‖V_{1/2−x} − V_{1/2}‖ = √(2 − √(1 − 2x) − √(1 + 2x))` (operator norm). Moreover
`‖V_{1/2−x} − V_{1/2}‖ = x + o(x)` as `x → 0⁺`, and `‖V_{1/2−x} − V_{1/2}‖ = |x| + o(x)` as
`x → 0` (the printed two-sided `x + o(x)` fails for `x < 0`, where the norm is `−x + o(x)`). -/
theorem eq_40 (d : ℕ) (hd : 1 ≤ d) :
    (∀ x : ℝ, x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      ‖erasureIsometry d (1 / 2 - x) - erasureIsometry d (1 / 2)‖ =
        Real.sqrt (2 - Real.sqrt (1 - 2 * x) - Real.sqrt (1 + 2 * x))) ∧
    (fun x : ℝ => ‖erasureIsometry d (1 / 2 - x) - erasureIsometry d (1 / 2)‖ - x)
      =o[𝓝[≥] (0 : ℝ)] (fun x : ℝ => x) ∧
    (fun x : ℝ => ‖erasureIsometry d (1 / 2 - x) - erasureIsometry d (1 / 2)‖ - |x|)
      =o[𝓝 (0 : ℝ)] (fun x : ℝ => x) := by sorry

end ShirokovInputDim
