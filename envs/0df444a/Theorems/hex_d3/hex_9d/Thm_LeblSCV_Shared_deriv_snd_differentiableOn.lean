-- Prove2me | Theorems.hex_d3.hex_9d.Thm_LeblSCV_Shared_deriv_snd_differentiableOn
-- name    : LeblSCV.Shared.deriv_snd_differentiableOn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T10:06:45.739806+00:00
-- url     : https://prove2.me/theorems/d39d1641-83b3-4c20-a885-efd76508b612
-- title:
--   The partial derivative $\partial f/\partial z_n$ of a holomorphic function is holomorphic
-- statement:
--   Let $E$ be a finite-dimensional complex normed space and let $U\subseteq E\times\mathbb C$ be open. Write points of $E\times\mathbb C$ as $(x,w)$. If $f$ is holomorphic on $U$, then its partial derivative in the last variable,
--   $$(x,w)\longmapsto \frac{\partial f}{\partial w}(x,w),$$
--   is again holomorphic on $U$.
--
--   In the proof of the Weierstrass preparation theorem the zeros of $z_n\mapsto f(z',z_n)$ are counted, and their power sums computed, by integrals of $\zeta^j\,\frac{\partial f}{\partial z_n}(z',\zeta)/f(z',\zeta)$; this statement makes those integrands holomorphic in $z'$.
--
--   **Formalization Note.** $\frac{\partial f}{\partial w}(x,w)$ is the one-variable derivative `deriv (fun w => f (x, w)) w` of the slice through $(x,w)$; holomorphic means `DifferentiableOn ℂ` on the open set $U$.
-- source:
--   J. Lebl, Tasty Bits of Several Complex Variables, version 4.4 (2026), https://www.jirka.org/scv/scv.pdf, Chapter 6, proof of Theorem 6.2.3 (Weierstrass preparation theorem), pp. 170-171, where the integrand involves the partial derivative of f in z_n.

import Mathlib

namespace LeblSCV.Shared

theorem deriv_snd_differentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set (E × ℂ)} (hU : IsOpen U) {f : E × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun p : E × ℂ => deriv (fun w => f (p.1, w)) p.2) U := by sorry

end LeblSCV.Shared
