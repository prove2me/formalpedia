-- Prove2me | Theorems.hex_da.hex_4a.Thm_DerivativeChainContinuation_sixth11_branch_correction_bounds
-- name    : DerivativeChainContinuation.sixth11_branch_correction_bounds
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:29:28.201467+00:00
-- url     : https://prove2.me/theorems/da4a4ed5-3e92-452c-969f-3419c669263c
-- title:
--   Signed branch correction bounds for sixth-power row 11
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $i\in I_{3}$, $z\in \mathbb C$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(0 < \operatorname{Re}\left(z\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(z\right)\right)\\
--   &\left(\frac{4}{5} \le \left(\operatorname{Re}\left(z\right)\right)^{2}\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(\left(\left|\frac{\operatorname{Re}\left(\operatorname{sixth11Remainder}\!\left(i, z\right)\right)}{\operatorname{Re}\left(z\right)}\right| \le \operatorname{sixth11CorrectionBudget}\!\left(i\right)\right) \land \left(\left|\frac{\operatorname{Im}\left(\operatorname{sixth11Remainder}\!\left(i, z\right)\right)}{\operatorname{Im}\left(z\right)}\right| \le \operatorname{sixth11CorrectionBudget}\!\left(i\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth11CorrectionBudget`, `DerivativeChainContinuation.sixth11Remainder` retain their exact imported definitions. Combine the earlier exact coefficient estimates and analytic inequalities on the displayed domain. The proof retains the specified coefficient tables, radii, signs, and rational constants rather than replacing them by numerical approximations.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11Bounds.lean, lines 13-29, SHA-256 3f2651f724c10e3fa82f12d2190ed6554bdfaa888e051c4973cce83c6b885788. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_bc.hex_2b.Def_DerivativeChainContinuation_Sixth11CertifiedGraphs
import Definitions.hex_b0.hex_b9.Def_DerivativeChainContinuation_Sixth11GraphCoefficientDefs
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators

theorem DerivativeChainContinuation.sixth11_branch_correction_bounds (i : Fin 3) (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 4/5≤z.re^2) :
    |(sixth11Remainder i z).re/z.re|≤ sixth11CorrectionBudget i ∧
      |(sixth11Remainder i z).im/z.im|≤ sixth11CorrectionBudget i := by sorry
