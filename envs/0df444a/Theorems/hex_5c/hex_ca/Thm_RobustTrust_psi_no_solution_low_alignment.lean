-- Prove2me | Theorems.hex_5c.hex_ca.Thm_RobustTrust_psi_no_solution_low_alignment
-- name    : RobustTrust.psi_no_solution_low_alignment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:50:09.894326+00:00
-- url     : https://prove2.me/theorems/5cca449a-20d4-5012-8424-ef767097312e
-- title:
--   Conditions (8)–(9) are incompatible with $\alpha\le 1/2$
-- statement:
--   Let $\tau$ be a continuous density, strictly positive on $[0,1]$, and let $V$ be integrable on $[0,1]$ with $V>0$ on $(0,1)$ (in the paper $V=U''$). For $\underline\mu\le\bar\mu$ write $b=b(\underline\mu,\bar\mu)=\int_{\underline\mu}^{\bar\mu}xV(x)\,dx\big/\int_{\underline\mu}^{\bar\mu}V(x)\,dx$ for the cutoff (7) (with $b(\mu,\mu)=\mu$), and
--
--   $$\Psi_1=\alpha\int_0^{\underline\mu}(x-\underline\mu)\tau(x)\,dx+(1-\alpha)\int_b^1(x-\underline\mu)\tau(x)\,dx,\qquad \Psi_2=\alpha\int_{\bar\mu}^1(x-\bar\mu)\tau(x)\,dx+(1-\alpha)\int_0^b(x-\bar\mu)\tau(x)\,dx.$$
--
--   The equations $\Psi_1=\Psi_2=0$ are equivalent to the first-order conditions (8)–(9).
--
--   **Statement.** If $0\le\alpha\le 1/2$ and $0\le\underline\mu<\bar\mu\le1$, then $\Psi_1(\underline\mu,\bar\mu)=0$ and $\Psi_2(\underline\mu,\bar\mu)=0$ cannot both hold.
--
--   This is the step of the proof of Proposition 1 showing that a non-degenerate trust interval is impossible below alignment $1/2$.
--
--   **Formalization Note.** Each product is parenthesized explicitly, so $\Psi_1$ and $\Psi_2$ are the sums of the two integrals, as in the paper. The paper states the incompatibility for $\alpha<1/2$; at $\alpha=1/2$ it also holds whenever $\underline\mu<\bar\mu$.
-- source:
--   Dworczak–Smolin, Robust Trust, arXiv:2602.09490v3, Appendix A.6 (Proof of Proposition 1), pp. 62–63 (PDF 63–64): 'conditions (8) and (9) are incompatible with α < 1/2'

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary
open MeasureTheory Set

namespace RobustTrust
theorem psi_no_solution_low_alignment (dens V : ℝ → ℝ) (hd : ContinuousOn dens (Icc 0 1)) (hdp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dens x)
    (hVi : IntervalIntegrable V volume 0 1) (hVp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < V x)
    (α lo hi : ℝ) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (h0 : 0 ≤ lo) (hlh : lo < hi) (h1 : hi ≤ 1) :
    ¬ (((α * (∫ x in (0 : ℝ)..lo, (x - lo) * dens x)) +
        (1 - α) * (∫ x in (cutoffB V lo hi)..1, (x - lo) * dens x) = 0) ∧
      ((α * (∫ x in hi..1, (x - hi) * dens x)) +
        (1 - α) * (∫ x in (0 : ℝ)..(cutoffB V lo hi), (x - hi) * dens x) = 0)) := by sorry
end RobustTrust
