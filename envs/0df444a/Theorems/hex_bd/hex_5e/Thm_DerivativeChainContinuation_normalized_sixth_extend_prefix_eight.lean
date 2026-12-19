-- Prove2me | Theorems.hex_bd.hex_5e.Thm_DerivativeChainContinuation_normalized_sixth_extend_prefix_eight
-- name    : DerivativeChainContinuation.normalized_sixth_extend_prefix_eight
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:16:13.825194+00:00
-- url     : https://prove2.me/theorems/bd5e7f3c-f550-47e1-9771-e4d1a772e825
-- title:
--   Extend the normalized sixth-power prefix beyond row eight
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $β\in \mathbb C$, $f\colon \bigl(I_{8}\longrightarrow \mathbb C\bigr)$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(0 \le \operatorname{Re}\left(β\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(β\right)\right)\\
--   &\forall i\in I_{8},\quad \left(\operatorname{iterate}\!\left(\operatorname{coe}\!\left(\mathrm D\right), \left(18 - \left(i + 1\right)\right), \left(\left(\left(\left(X\right)^{3} - \left(\operatorname{C}\!\left(\frac{17}{2}\right) \, X\right)\right) - \left(136 \, \operatorname{C}\!\left(β\right)\right)\right)\right)^{6}\right)\!\left(f\!\left(i\right)\right) = 0\right)\\
--   &\left(f\!\left(0\right) = 0\right)\\
--   &\operatorname{Monotone}\!\left(\bigl(i_{1}\in I_{8}\longmapsto \operatorname{Re}\left(f\!\left(i_{1}\right)\right)\bigr)\right)\\
--   &\operatorname{Monotone}\!\left(\bigl(i_{2}\in I_{8}\longmapsto \operatorname{Im}\left(f\!\left(i_{2}\right)\right)\bigr)\right)\\
--   &\left(0 < \operatorname{Im}\left(f\!\left(7\right)\right)\right)\\
--   &\left(\frac{26}{5} < \left(\operatorname{Re}\left(f\!\left(7\right)\right)\right)^{2}\right)\\
--   &\left(\frac{β}{f\!\left(7\right)} = \left(\left(\left(\frac{\left(91 - \left(3 \, \sqrt{429}\right)\right)}{1360} \, \left(f\!\left(7\right)\right)^{2}\right) - \left(\frac{13}{55} - \frac{\left(27 \, \sqrt{429}\right)}{4840}\right)\right) + \frac{\operatorname{sixthOcticRemainder}\!\left(f\!\left(7\right)\right)}{f\!\left(7\right)}\right)\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \exists g\colon \bigl(I_{9}\longrightarrow \mathbb C\bigr),\quad \left(\forall i_{3}\in I_{8},\quad \left(g\!\left(\operatorname{castSucc}\!\left(i_{3}\right)\right) = f\!\left(i_{3}\right)\right) \land \left(\forall i_{4}\in I_{9},\quad \left(\operatorname{iterate}\!\left(\operatorname{coe}\!\left(\mathrm D\right), \left(18 - \left(i_{4} + 1\right)\right), \left(\left(\left(\left(X\right)^{3} - \left(\operatorname{C}\!\left(\frac{17}{2}\right) \, X\right)\right) - \left(136 \, \operatorname{C}\!\left(β\right)\right)\right)\right)^{6}\right)\!\left(g\!\left(i_{4}\right)\right) = 0\right) \land \left(\left(g\!\left(0\right) = 0\right) \land \left(\operatorname{Monotone}\!\left(\bigl(i_{5}\in I_{9}\longmapsto \operatorname{Re}\left(g\!\left(i_{5}\right)\right)\bigr)\right) \land \left(\operatorname{Monotone}\!\left(\bigl(i_{6}\in I_{9}\longmapsto \operatorname{Im}\left(g\!\left(i_{6}\right)\right)\bigr)\right) \land \left(\left(0 < \operatorname{Im}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right) \land \left(\left(\frac{7}{10} < \left(\operatorname{Re}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)^{2}\right) \land \left(\left(\frac{\operatorname{sixthPhysicalParameter}\!\left(β\right)}{\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)} = \left(\left(\left(\operatorname{sixth9Alpha}\!\left(0\right) \, \left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)^{2}\right) - \operatorname{sixth9Slope}\!\left(0\right)\right) + \frac{\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)}{\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)}\right)\right) \land \left(\left(0 < \frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Re}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)}\right) \land \left(\left(\frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Re}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)} \le \frac{11}{100}\right) \land \left(\left(\frac{\operatorname{Im}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Im}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)} < 0\right) \land \left(\left(0 \le \frac{\left(\left(3 \, \frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Re}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)}\right) - \frac{\operatorname{Im}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Im}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)}\right)}{2}\right) \land \left(\left(\frac{\left(\left(3 \, \frac{\operatorname{Re}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Re}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)}\right) - \frac{\operatorname{Im}\left(\operatorname{sixth9Remainder}\!\left(0, \left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)}{\operatorname{Im}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)}\right)}{2} \le \frac{39}{200}\right) \land \left(\frac{7}{10} \le \left(\left(\operatorname{Re}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)^{2} - \left(3 \, \left(\operatorname{Im}\left(\left(\operatorname{sixthPhysicalScale} \, g\!\left(8\right)\right)\right)\right)^{2}\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth9Alpha`, `DerivativeChainContinuation.sixth9Remainder`, `DerivativeChainContinuation.sixth9Slope`, `DerivativeChainContinuation.sixthPhysicalParameter`, `DerivativeChainContinuation.sixthPhysicalScale`, `DerivativeChainPrivate.sixthOcticRemainder` retain their exact imported definitions. Apply the selected step at the last vertex and parameter of the given prefix, then extend the finite function by the constructed witness. Every earlier actual-root equation and coordinate inequality is inherited pointwise; the new endpoint supplies the additional equation and inequalities.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/SixthPrefixNine.lean, lines 9-101, SHA-256 87197fefe886aaa809157fe39cc1327d89e813f45016d6a585e73fdaa1ffb88d. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_00.hex_42.Def_DerivativeChainContinuation_Sixth9CertifiedGraphs
import Definitions.hex_a0.hex_85.Def_DerivativeChainContinuation_SixthPhysicalNormalization
import Definitions.hex_c6.hex_55.Def_DerivativeChainPrivate_SixthOcticErrorDerivative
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

theorem DerivativeChainContinuation.normalized_sixth_extend_prefix_eight (β : ℂ) (hR : 0≤β.re) (hI : 0<β.im) (f : Fin 8 → ℂ)
    (hfroot : ∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (f i)=0)
    (hf0 : f 0=0) (hfr : Monotone (fun i => (f i).re)) (hfi : Monotone (fun i => (f i).im))
    (hfim : 0<(f 7).im) (hfX : 26/5<(f 7).re^2)
    (hfinv : β/f 7=(((91-3*Real.sqrt 429)/1360:ℝ):ℂ)*(f 7)^2-
      ((13/55-27*Real.sqrt 429/4840:ℝ):ℂ)+sixthOcticRemainder (f 7)/f 7) :
    ∃ g : Fin 9 → ℂ,
      (∀ i : Fin 8,g i.castSucc=f i) ∧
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
