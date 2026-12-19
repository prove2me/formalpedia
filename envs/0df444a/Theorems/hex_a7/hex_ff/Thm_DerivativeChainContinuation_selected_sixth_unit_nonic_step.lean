-- Prove2me | Theorems.hex_a7.hex_ff.Thm_DerivativeChainContinuation_selected_sixth_unit_nonic_step
-- name    : DerivativeChainContinuation.selected_sixth_unit_nonic_step
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:15:23.444477+00:00
-- url     : https://prove2.me/theorems/a7ffb8b4-93ed-4afd-9a22-ebd8d0bc9747
-- title:
--   A same-point selected ninth-row root after the incoming vertex
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $Γ\in \mathbb C$, $w\in \mathbb C$, $E\in \mathbb C$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(0 \le \operatorname{Re}\left(Γ\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(Γ\right)\right)\\
--   &\left(0 < \operatorname{Re}\left(w\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(w\right)\right)\\
--   &\left(\frac{3}{5} \le \left(\operatorname{Re}\left(w\right)\right)^{2}\right)\\
--   &\left(\operatorname{iterate}\!\left(\operatorname{coe}\!\left(\mathrm D\right), 10, \left(\left(\left(\left(X\right)^{3} - X\right) - \operatorname{C}\!\left(Γ\right)\right)\right)^{6}\right)\!\left(w\right) = 0\right)\\
--   &\left(\frac{Γ}{w} = \left(\left(\left(\operatorname{sixthUnitOcticAlpha} \, \left(w\right)^{2}\right) - \operatorname{sixthUnitOcticSlope}\right) + \frac{E}{w}\right)\right)\\
--   &\left(\frac{\operatorname{Re}\left(E\right)}{\operatorname{Re}\left(w\right)} \le \frac{18}{125}\right)\\
--   &\left(\frac{\operatorname{Im}\left(E\right)}{\operatorname{Im}\left(w\right)} \le 0\right)\\
--   &\left(\frac{\left(\left(3 \, \frac{\operatorname{Re}\left(E\right)}{\operatorname{Re}\left(w\right)}\right) - \frac{\operatorname{Im}\left(E\right)}{\operatorname{Im}\left(w\right)}\right)}{2} \le \frac{73}{250}\right)\\
--   &\left(\frac{3}{5} \le \left(\left(\operatorname{Re}\left(w\right)\right)^{2} - \left(3 \, \left(\operatorname{Im}\left(w\right)\right)^{2}\right)\right)\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \exists z\in \mathbb C,\quad \left(\left(\operatorname{iterate}\!\left(\operatorname{coe}\!\left(\mathrm D\right), 9, \left(\left(\left(\left(X\right)^{3} - X\right) - \operatorname{C}\!\left(Γ\right)\right)\right)^{6}\right)\!\left(z\right) = 0\right) \land \left(\left(\operatorname{Re}\left(w\right) \le \operatorname{Re}\left(z\right)\right) \land \left(\left(\operatorname{Im}\left(w\right) \le \operatorname{Im}\left(z\right)\right) \land \left(\left(0 < \operatorname{Im}\left(z\right)\right) \land \left(\left(\frac{7}{10} < \left(\operatorname{Re}\left(z\right)\right)^{2}\right) \land \left(\left(\frac{Γ}{z} = \left(\left(\left(\operatorname{sixth9Alpha}\!\left(0\right) \, \left(z\right)^{2}\right) - \operatorname{sixth9Slope}\!\left(0\right)\right) + \frac{\operatorname{sixth9Remainder}\!\left(0, z\right)}{z}\right)\right) \land \left(\left(0 < \frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, z\right)\right)}{\operatorname{Re}\left(z\right)}\right) \land \left(\left(\frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, z\right)\right)}{\operatorname{Re}\left(z\right)} \le \frac{11}{100}\right) \land \left(\left(\frac{\operatorname{Im}\left(\operatorname{sixth9Remainder}\!\left(0, z\right)\right)}{\operatorname{Im}\left(z\right)} < 0\right) \land \left(\left(0 \le \frac{\left(\left(3 \, \frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, z\right)\right)}{\operatorname{Re}\left(z\right)}\right) - \frac{\operatorname{Im}\left(\operatorname{sixth9Remainder}\!\left(0, z\right)\right)}{\operatorname{Im}\left(z\right)}\right)}{2}\right) \land \left(\left(\frac{\left(\left(3 \, \frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, z\right)\right)}{\operatorname{Re}\left(z\right)}\right) - \frac{\operatorname{Im}\left(\operatorname{sixth9Remainder}\!\left(0, z\right)\right)}{\operatorname{Im}\left(z\right)}\right)}{2} \le \frac{39}{200}\right) \land \left(\frac{7}{10} \le \left(\left(\operatorname{Re}\left(z\right)\right)^{2} - \left(3 \, \left(\operatorname{Im}\left(z\right)\right)^{2}\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth9Alpha`, `DerivativeChainContinuation.sixth9Remainder`, `DerivativeChainContinuation.sixth9Slope`, `DerivativeChainContinuation.sixthUnitOcticAlpha`, `DerivativeChainContinuation.sixthUnitOcticSlope` retain their exact imported definitions. Construct the outgoing polynomial root through the certified inverse branches. Use the incoming inverse identity and explicit error bounds to select a branch at the same incoming point, then prove both coordinate comparisons and every outgoing inverse/error bound for the single constructed root.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9Step.lean, lines 10-79, SHA-256 5dde37430965716373e320925d7f7a332d9dcd59f1c1e4db62730416a43dba90. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_00.hex_42.Def_DerivativeChainContinuation_Sixth9CertifiedGraphs
import Definitions.hex_76.hex_32.Def_DerivativeChainContinuation_Sixth9Scalars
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

theorem DerivativeChainContinuation.selected_sixth_unit_nonic_step (Γ w E : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hwx : 0<w.re) (hwy : 0<w.im) (hwX : 3/5≤w.re^2)
    (hwroot : (derivative^[10] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval w=0)
    (hwinv : Γ/w=(sixthUnitOcticAlpha:ℂ)*w^2-(sixthUnitOcticSlope:ℂ)+E/w)
    (hwA : E.re/w.re≤18/125) (hwB : E.im/w.im≤0)
    (hwC : (3*(E.re/w.re)-E.im/w.im)/2≤73/250)
    (hwW : 3/5≤w.re^2-3*w.im^2) :
    ∃ z : ℂ,(derivative^[9] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=0 ∧
      w.re≤z.re ∧ w.im≤z.im ∧ 0<z.im ∧ 7/10<z.re^2 ∧
      Γ/z=(sixth9Alpha 0:ℂ)*z^2-(sixth9Slope 0:ℂ)+sixth9Remainder 0 z/z ∧
      0<(sixth9Remainder 0 z).re/z.re ∧ (sixth9Remainder 0 z).re/z.re≤11/100 ∧
      (sixth9Remainder 0 z).im/z.im<0 ∧
      0≤(3*((sixth9Remainder 0 z).re/z.re)-(sixth9Remainder 0 z).im/z.im)/2 ∧
      (3*((sixth9Remainder 0 z).re/z.re)-(sixth9Remainder 0 z).im/z.im)/2≤39/200 ∧
      7/10≤z.re^2-3*z.im^2 := by sorry
