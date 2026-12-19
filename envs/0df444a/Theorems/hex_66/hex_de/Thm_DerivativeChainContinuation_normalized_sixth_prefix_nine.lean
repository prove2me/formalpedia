-- Prove2me | Theorems.hex_66.hex_de.Thm_DerivativeChainContinuation_normalized_sixth_prefix_nine
-- name    : DerivativeChainContinuation.normalized_sixth_prefix_nine
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:13:50.726114+00:00
-- url     : https://prove2.me/theorems/66ded5e7-0b79-41fc-92cf-f1194c059544
-- title:
--   Existence of the normalized sixth-power prefix through row nine
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $β\in \mathbb C$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(0 \le \operatorname{Re}\left(β\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(β\right)\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \exists g\colon \bigl(I_{9}\longrightarrow \mathbb C\bigr),\quad \left(\forall i\in I_{9},\quad \left(\operatorname{iterate}\!\left(\operatorname{coe}\!\left(\mathrm D\right), \left(18 - \left(i + 1\right)\right), \left(\left(\left(\left(X\right)^{3} - \left(\operatorname{C}\!\left(\frac{17}{2}\right) \, X\right)\right) - \left(136 \, \operatorname{C}\!\left(β\right)\right)\right)\right)^{6}\right)\!\left(g\!\left(i\right)\right) = 0\right) \land \left(\left(g\!\left(0\right) = 0\right) \land \left(\operatorname{Monotone}\!\left(\bigl(i_{1}\in I_{9}\longmapsto \operatorname{Re}\left(g\!\left(i_{1}\right)\right)\bigr)\right) \land \left(\operatorname{Monotone}\!\left(\bigl(i_{2}\in I_{9}\longmapsto \operatorname{Im}\left(g\!\left(i_{2}\right)\right)\bigr)\right) \land \left(\left(0 < \operatorname{Im}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right) \land \left(\left(\frac{7}{10} < \left(\operatorname{Re}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)^{2}\right) \land \left(\left(\frac{\operatorname{sixthPhysicalParameter}\!\left(β\right)}{\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)} = \left(\left(\left(\operatorname{sixth9Alpha}\!\left(0\right) \, \left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)^{2}\right) - \operatorname{sixth9Slope}\!\left(0\right)\right) + \frac{\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)}{\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)}\right)\right) \land \left(\left(0 < \frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Re}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)}\right) \land \left(\left(\frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Re}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)} \le \frac{11}{100}\right) \land \left(\left(\frac{\operatorname{Im}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Im}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)} < 0\right) \land \left(\left(0 \le \frac{\left(\left(3 \, \frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Re}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)}\right) - \frac{\operatorname{Im}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Im}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)}\right)}{2}\right) \land \left(\left(\frac{\left(\left(3 \, \frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Re}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)}\right) - \frac{\operatorname{Im}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Im}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)}\right)}{2} \le \frac{39}{200}\right) \land \left(\frac{7}{10} \le \left(\left(\operatorname{Re}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)^{2} - \left(3 \, \left(\operatorname{Im}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)^{2}\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth9Alpha`, `DerivativeChainContinuation.sixth9Remainder`, `DerivativeChainContinuation.sixth9Slope`, `DerivativeChainContinuation.sixthPhysicalParameter`, `DerivativeChainContinuation.sixthPhysicalScale` retain their exact imported definitions. Extend the verified earlier prefix by one selected actual derivative root at the same parameter and incoming point. The extension leaves every earlier vertex unchanged and combines the previous monotonicity inequalities with the new coordinatewise comparison.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/SixthPrefixNine.lean, lines 103-119, SHA-256 87197fefe886aaa809157fe39cc1327d89e813f45016d6a585e73fdaa1ffb88d. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_00.hex_42.Def_DerivativeChainContinuation_Sixth9CertifiedGraphs
import Definitions.hex_a0.hex_85.Def_DerivativeChainContinuation_SixthPhysicalNormalization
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

theorem DerivativeChainContinuation.normalized_sixth_prefix_nine (β : ℂ) (hR : 0≤β.re) (hI : 0<β.im) :
    ∃ g : Fin 9 → ℂ,
      (∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (g i)=0) ∧
      g 0=0 ∧ Monotone (fun i => (g i).re) ∧ Monotone (fun i => (g i).im) ∧
      let v:=(sixthPhysicalScale:ℂ)*g 8
      let Γ:=sixthPhysicalParameter β
      0<v.im ∧ 7/10<v.re^2 ∧
      Γ/v=(sixth9Alpha 0:ℂ)*v^2-(sixth9Slope 0:ℂ)+sixth9Remainder 0 v/v ∧
      0<(sixth9Remainder 0 v).re/v.re ∧ (sixth9Remainder 0 v).re/v.re≤11/100 ∧
      (sixth9Remainder 0 v).im/v.im<0 ∧
      0≤(3*((sixth9Remainder 0 v).re/v.re)-(sixth9Remainder 0 v).im/v.im)/2 ∧
      (3*((sixth9Remainder 0 v).re/v.re)-(sixth9Remainder 0 v).im/v.im)/2≤39/200 ∧
      7/10≤v.re^2-3*v.im^2 := by sorry
