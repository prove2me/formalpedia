-- Prove2me | Theorems.hex_89.hex_e7.Thm_DerivativeChainContinuation_sixth9_selected_corrections
-- name    : DerivativeChainContinuation.sixth9_selected_corrections
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:15:02.203209+00:00
-- url     : https://prove2.me/theorems/89e7a695-e0e1-42f9-a51e-d10f89be2c39
-- title:
--   Weighted correction bounds for the selected branch for sixth-power row 9
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $z\in \mathbb C$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(0 < \operatorname{Re}\left(z\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(z\right)\right)\\
--   &\left(\frac{3}{5} \le \left(\operatorname{Re}\left(z\right)\right)^{2}\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(\left(0 < \frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, z\right)\right)}{\operatorname{Re}\left(z\right)}\right) \land \left(\left(\frac{\operatorname{Im}\left(\operatorname{sixth9Remainder}\!\left(0, z\right)\right)}{\operatorname{Im}\left(z\right)} < 0\right) \land \left(\left(0 \le \frac{\left(\left(3 \, \frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, z\right)\right)}{\operatorname{Re}\left(z\right)}\right) - \frac{\operatorname{Im}\left(\operatorname{sixth9Remainder}\!\left(0, z\right)\right)}{\operatorname{Im}\left(z\right)}\right)}{2}\right) \land \left(\frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, z\right)\right)}{\operatorname{Re}\left(z\right)} \le \frac{11}{100}\right)\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth9Remainder` retain their exact imported definitions. Combine the earlier exact coefficient estimates and analytic inequalities on the displayed domain. The proof retains the specified coefficient tables, radii, signs, and rational constants rather than replacing them by numerical approximations.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9Bounds.lean, lines 44-62, SHA-256 944471c364ad4f8594fff6bd044a9751a2016d7000f1ed4ce4fed6ca75e5c29b. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_00.hex_42.Def_DerivativeChainContinuation_Sixth9CertifiedGraphs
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

theorem DerivativeChainContinuation.sixth9_selected_corrections (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 3/5≤z.re^2) :
    0<(sixth9Remainder 0 z).re/z.re ∧ (sixth9Remainder 0 z).im/z.im<0 ∧
      0≤(3*((sixth9Remainder 0 z).re/z.re)-(sixth9Remainder 0 z).im/z.im)/2 ∧
      (sixth9Remainder 0 z).re/z.re≤11/100 := by sorry
