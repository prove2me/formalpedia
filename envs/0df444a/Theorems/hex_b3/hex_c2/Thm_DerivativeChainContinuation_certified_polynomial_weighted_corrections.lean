-- Prove2me | Theorems.hex_b3.hex_c2.Thm_DerivativeChainContinuation_certified_polynomial_weighted_corrections
-- name    : DerivativeChainContinuation.certified_polynomial_weighted_corrections
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:55:26.338755+00:00
-- url     : https://prove2.me/theorems/b3c2b8b1-f187-4a1b-ae0f-a805e6659b18
-- title:
--   Certified polynomial weighted corrections
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $n\in \mathbb N$, $c\colon \bigl(I_{\left(n + 2\right)}\longrightarrow \mathbb R\bigr)$, $W\colon \bigl(\mathbb C\longrightarrow \mathbb C\bigr)$, $M\in \mathbb R$, $T\in \mathbb R$, $z\in \mathbb C$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(0 \le M\right)\\
--   &\left(\frac{3}{5} \le T\right)\\
--   &\operatorname{DifferentiableOn}\!\left(\mathbb C, \operatorname{certifiedGraphTail}\!\left(W, \operatorname{realPowerPolynomial}\!\left(c\right)\right), B(0,2)\right)\\
--   &\forall t\in \mathbb C,\quad \bigl(\left(\left\|t\right\| < 2\right)\Longrightarrow \left(\left\|\operatorname{certifiedGraphTail}\!\left(W, \operatorname{realPowerPolynomial}\!\left(c\right), t\right)\right\| \le M\right)\bigr)\\
--   &\forall x\in \mathbb R,\quad \bigl(\left(\left|x\right| < 2\right)\Longrightarrow \left(\operatorname{Im}\left(\operatorname{certifiedGraphTail}\!\left(W, \operatorname{realPowerPolynomial}\!\left(c\right), x\right)\right) = 0\right)\bigr)\\
--   &\left(0 < \operatorname{Re}\left(z\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(z\right)\right)\\
--   &\left(T \le \left(\operatorname{Re}\left(z\right)\right)^{2}\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(\left(\frac{\operatorname{Re}\left(\operatorname{certifiedPolynomialRemainder}\!\left(c, W, z\right)\right)}{\operatorname{Re}\left(z\right)} \le \left(\sum_{i\in \mathsf{univ}} \left(\left|c\!\left(\left(\left(i+1\right)+1\right)\right)\right| \, \left(\left(T\right)^{-1}\right)^{\left(i + 1\right)}\right) + \frac{\left(28 \, M\right)}{T}\right)\right) \land \left(\frac{\left(\left(3 \, \frac{\operatorname{Re}\left(\operatorname{certifiedPolynomialRemainder}\!\left(c, W, z\right)\right)}{\operatorname{Re}\left(z\right)}\right) - \frac{\operatorname{Im}\left(\operatorname{certifiedPolynomialRemainder}\!\left(c, W, z\right)\right)}{\operatorname{Im}\left(z\right)}\right)}{2} \le \left(\sum_{i_{1}\in \mathsf{univ}} \left(\left(\left|c\!\left(\left(\left(i_{1}+1\right)+1\right)\right)\right| \, \left(i_{1} + 2\right)\right) \, \left(\left(T\right)^{-1}\right)^{\left(i_{1} + 1\right)}\right) + \frac{\left(56 \, M\right)}{T}\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.certifiedGraphTail`, `DerivativeChainContinuation.certifiedPolynomialRemainder`, `DerivativeChainContinuation.realPowerPolynomial` retain their exact imported definitions. Combine the earlier exact coefficient estimates and analytic inequalities on the displayed domain. The proof retains the specified coefficient tables, radii, signs, and rational constants rather than replacing them by numerical approximations.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/CertifiedGraphBounds.lean, lines 8-55, SHA-256 477fc911277c14cf980a597bcd0f3f23bc458eaea6cb17eeae2edda2a121ae21. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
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

theorem DerivativeChainContinuation.certified_polynomial_weighted_corrections (n : ℕ) (c : Fin (n+2) → ℝ)
    (W : ℂ → ℂ) (M T : ℝ) (hM : 0≤M) (hT : 3/5≤T)
    (hhol : DifferentiableOn ℂ (certifiedGraphTail W (realPowerPolynomial c)) (Metric.ball 0 2))
    (hbound : ∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail W (realPowerPolynomial c) t‖≤M)
    (hreal : ∀ x : ℝ,|x|<2 → (certifiedGraphTail W (realPowerPolynomial c) (x:ℂ)).im=0)
    (z : ℂ) (hx : 0<z.re) (hy : 0<z.im) (hX : T≤z.re^2) :
    (certifiedPolynomialRemainder c W z).re/z.re≤
      (∑ i : Fin n,|c i.succ.succ| *(T⁻¹)^(i.val+1))+28*M/T ∧
    (3*((certifiedPolynomialRemainder c W z).re/z.re)-
      (certifiedPolynomialRemainder c W z).im/z.im)/2≤
      (∑ i : Fin n,|c i.succ.succ| *(i.val+2:ℝ)*(T⁻¹)^(i.val+1))+56*M/T := by sorry
