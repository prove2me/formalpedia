-- Prove2me | Theorems.hex_81.hex_8d.Thm_DerivativeChainContinuation_sixth11_selected_corrections
-- name    : DerivativeChainContinuation.sixth11_selected_corrections
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:28:56.722206+00:00
-- url     : https://prove2.me/theorems/818d0e8d-ead2-4117-a339-7d5415b622ac
-- title:
--   Weighted correction bounds for the selected branch for sixth-power row 11
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $z\in \mathbb C$. Assume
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
--   \left(\left(0 < \frac{\operatorname{Re}\left(\operatorname{sixth11Remainder}\!\left(0, z\right)\right)}{\operatorname{Re}\left(z\right)}\right) \land \left(\left(\frac{\operatorname{Im}\left(\operatorname{sixth11Remainder}\!\left(0, z\right)\right)}{\operatorname{Im}\left(z\right)} < 0\right) \land \left(\left(0 \le \frac{\left(\left(3 \, \frac{\operatorname{Re}\left(\operatorname{sixth11Remainder}\!\left(0, z\right)\right)}{\operatorname{Re}\left(z\right)}\right) - \frac{\operatorname{Im}\left(\operatorname{sixth11Remainder}\!\left(0, z\right)\right)}{\operatorname{Im}\left(z\right)}\right)}{2}\right) \land \left(\frac{\operatorname{Re}\left(\operatorname{sixth11Remainder}\!\left(0, z\right)\right)}{\operatorname{Re}\left(z\right)} \le \frac{81}{2000}\right)\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth11Remainder` retain their exact imported definitions. Combine the earlier exact coefficient estimates and analytic inequalities on the displayed domain. The proof retains the specified coefficient tables, radii, signs, and rational constants rather than replacing them by numerical approximations.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11Bounds.lean, lines 31-49, SHA-256 3f2651f724c10e3fa82f12d2190ed6554bdfaa888e051c4973cce83c6b885788. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_bc.hex_2b.Def_DerivativeChainContinuation_Sixth11CertifiedGraphs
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

theorem DerivativeChainContinuation.sixth11_selected_corrections (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 4/5≤z.re^2) :
    0<(sixth11Remainder 0 z).re/z.re ∧ (sixth11Remainder 0 z).im/z.im<0 ∧
      0≤(3*((sixth11Remainder 0 z).re/z.re)-(sixth11Remainder 0 z).im/z.im)/2 ∧
      (sixth11Remainder 0 z).re/z.re≤81/2000 := by sorry
