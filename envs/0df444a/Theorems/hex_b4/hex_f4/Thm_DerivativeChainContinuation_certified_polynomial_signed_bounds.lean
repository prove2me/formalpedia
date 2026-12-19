-- Prove2me | Theorems.hex_b4.hex_f4.Thm_DerivativeChainContinuation_certified_polynomial_signed_bounds
-- name    : DerivativeChainContinuation.certified_polynomial_signed_bounds
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:54:42.974725+00:00
-- url     : https://prove2.me/theorems/b4f4771f-8c96-4888-a183-7e5850d273c1
-- title:
--   Certified polynomial signed bounds
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $n\in \mathbb N$, $c\colon \bigl(I_{\left(n + 3\right)}\longrightarrow \mathbb R\bigr)$, $W\colon \bigl(\mathbb C\longrightarrow \mathbb C\bigr)$, $M\in \mathbb R$, $δ\in \mathbb R$, $z\in \mathbb C$. Assume
--
--   $$
--   \begin{aligned}
--   &\operatorname{DifferentiableOn}\!\left(\mathbb C, \operatorname{certifiedGraphTail}\!\left(W, \operatorname{realPowerPolynomial}\!\left(c\right)\right), B(0,2)\right)\\
--   &\forall t\in \mathbb C,\quad \bigl(\left(\left\|t\right\| < 2\right)\Longrightarrow \left(\left\|\operatorname{certifiedGraphTail}\!\left(W, \operatorname{realPowerPolynomial}\!\left(c\right), t\right)\right\| \le M\right)\bigr)\\
--   &\forall x\in \mathbb R,\quad \bigl(\left(\left|x\right| < 2\right)\Longrightarrow \left(\operatorname{Im}\left(\operatorname{certifiedGraphTail}\!\left(W, \operatorname{realPowerPolynomial}\!\left(c\right), x\right)\right) = 0\right)\bigr)\\
--   &\left(\sum_{i\in \mathsf{univ}} \left(\left(\left|c\!\left(\left(\left(\left(i+1\right)+1\right)+1\right)\right)\right| \, \left(\left(2 \, i\right) + 3\right)\right) \, \left(\frac{5}{3}\right)^{\left(i + 1\right)}\right) \le δ\right)\\
--   &\left(0 < \operatorname{Re}\left(z\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(z\right)\right)\\
--   &\left(\left(\left\|\left(z\right)^{-1}\right\|\right)^{2} \le \frac{5}{3}\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(\left(\frac{\left(c\!\left(\left(\left(0+1\right)+1\right)\right) - \left(δ + \left(28 \, M\right)\right)\right)}{\left(\left(\operatorname{Re}\left(z\right)\right)^{2} + \left(\operatorname{Im}\left(z\right)\right)^{2}\right)} \le \frac{\operatorname{Re}\left(\operatorname{certifiedPolynomialRemainder}\!\left(c, W, z\right)\right)}{\operatorname{Re}\left(z\right)}\right) \land \left(\left(\frac{\operatorname{Re}\left(\operatorname{certifiedPolynomialRemainder}\!\left(c, W, z\right)\right)}{\operatorname{Re}\left(z\right)} \le \frac{\left(c\!\left(\left(\left(0+1\right)+1\right)\right) + \left(δ + \left(28 \, M\right)\right)\right)}{\left(\left(\operatorname{Re}\left(z\right)\right)^{2} + \left(\operatorname{Im}\left(z\right)\right)^{2}\right)}\right) \land \left(\left(\frac{\left(-\left(c\!\left(\left(\left(0+1\right)+1\right)\right) + \left(δ + \left(28 \, M\right)\right)\right)\right)}{\left(\left(\operatorname{Re}\left(z\right)\right)^{2} + \left(\operatorname{Im}\left(z\right)\right)^{2}\right)} \le \frac{\operatorname{Im}\left(\operatorname{certifiedPolynomialRemainder}\!\left(c, W, z\right)\right)}{\operatorname{Im}\left(z\right)}\right) \land \left(\frac{\operatorname{Im}\left(\operatorname{certifiedPolynomialRemainder}\!\left(c, W, z\right)\right)}{\operatorname{Im}\left(z\right)} \le \frac{\left(-\left(c\!\left(\left(\left(0+1\right)+1\right)\right) - \left(δ + \left(28 \, M\right)\right)\right)\right)}{\left(\left(\operatorname{Re}\left(z\right)\right)^{2} + \left(\operatorname{Im}\left(z\right)\right)^{2}\right)}\right)\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.certifiedGraphTail`, `DerivativeChainContinuation.certifiedPolynomialRemainder`, `DerivativeChainContinuation.realPowerPolynomial` retain their exact imported definitions. Combine the earlier exact coefficient estimates and analytic inequalities on the displayed domain. The proof retains the specified coefficient tables, radii, signs, and rational constants rather than replacing them by numerical approximations.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/CertifiedGraphSignedBounds.lean, lines 24-60, SHA-256 09cca25fe534a49027db70d6bc25e0d04a7ec8a8529599a0fac01d579179c263. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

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

theorem DerivativeChainContinuation.certified_polynomial_signed_bounds (n : ℕ) (c : Fin (n+3) → ℝ)
    (W : ℂ → ℂ) (M δ : ℝ)
    (hhol : DifferentiableOn ℂ (certifiedGraphTail W (realPowerPolynomial c)) (Metric.ball 0 2))
    (hbound : ∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail W (realPowerPolynomial c) t‖≤M)
    (hreal : ∀ x : ℝ,|x|<2 → (certifiedGraphTail W (realPowerPolynomial c) (x:ℂ)).im=0)
    (hpoly : (∑ i : Fin n,|c i.succ.succ.succ| *((2*i.val+3:ℕ):ℝ)*(5/3:ℝ)^(i.val+1))≤δ)
    (z : ℂ) (hx : 0<z.re) (hy : 0<z.im) (hInv : ‖z⁻¹‖^2≤5/3) :
    let γ:=c (0:Fin (n+1)).succ.succ
    let D:=δ+28*M
    let U:=z.re^2+z.im^2
    (γ-D)/U≤(certifiedPolynomialRemainder c W z).re/z.re ∧
      (certifiedPolynomialRemainder c W z).re/z.re≤(γ+D)/U ∧
      -(γ+D)/U≤(certifiedPolynomialRemainder c W z).im/z.im ∧
      (certifiedPolynomialRemainder c W z).im/z.im≤-(γ-D)/U := by sorry
