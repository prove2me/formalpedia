-- Prove2me | Theorems.hex_8b.hex_54.Thm_LefebvreVariations_laplace_caputoDeriv_order_one
-- name    : LefebvreVariations.laplace_caputoDeriv_order_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-12T01:02:05.929373+00:00
-- url     : https://prove2.me/theorems/8b546bc5-3d40-5fd1-8fee-dd39de401088
-- title:
--   Lefebvre's variations — Laplace transform of the Caputo derivative of order one
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   Let $f$ be of class $C^1$ on $[0,\infty)$ with $|f|$ and $|f'|$ eventually at most $M e^{\alpha t}$, and let $\mathrm{Re}\,s > \max(\alpha, 0)$. The Caputo derivative of order $\nu = 1$ is then just $f'$, and
--
--   $$\mathcal{L}[D^1 f](s) = s\,\mathcal{L}[f](s) - f(0),$$
--
--   the classical Laplace rule for differentiation. In the general fractional formula the sum over initial values has only the term $k=0$ at order one, because $\lceil\nu\rceil = 1$.
--
--   **Why this is a Lefebvre variation.** This is the order-one collapse of the general Caputo Laplace formula: at $\nu=1$ only $f(0)$ occurs, smoothness only needs to hold on $[0,\infty)$, and $f'$ is computed on $(0,\infty)$.
--
--   **Formalization Note.** Hypotheses are exactly those of `FractionalCalc.laplace_caputoDeriv` with $\nu=1$, $n=\lceil\nu\rceil=1$: `ContDiffOn` on `Ici 0`, exponential bounds for $f$ and `iteratedDeriv 1 f`.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). I. Podlubny, Fractional Differential Equations, Academic Press (1999), Section 2.8; the general formula is Eq. (24) there. Parent statement: FractionalCalc.laplace_caputoDeriv.

import Mathlib
import Definitions.hex_93.hex_63.Def_FractionalCalc_rlIntegral
import Definitions.hex_f2.hex_24.Def_FractionalCalc_caputoDeriv
import Definitions.hex_70.hex_17.Def_FractionalCalc_rlDeriv
import Definitions.hex_0f.hex_c5.Def_FractionalCalc_mittagLeffler
import Definitions.hex_9d.hex_ab.Def_QueueingFundamentals_Transient_laplace

set_option autoImplicit false

open MeasureTheory Set Classical QueueingFundamentals.Transient

namespace LefebvreVariations

/-- **Laplace transform of the Caputo derivative of order one.** For `f` of class `C¹` on `[0, ∞)` with
`|f|` and `|f'|` eventually at most `M e^{α t}`, and `Re s > max(α, 0)`, the Caputo derivative of order
`ν = 1` is `f'` and
`L[D^1 f](s) = s L[f](s) - f(0)`, the classical rule for differentiation (Podlubny, *Fractional Differential
Equations*, Academic Press 1999, Section 2.8, cited from memory; the general formula is Eq. 24 of the same
treatment of fractional calculus).

**Formalization Note.** Exactly the hypotheses of `FractionalCalc.laplace_caputoDeriv`, with `ν = 1`,
`n = ⌈ν⌉ = 1`: smoothness is only `ContDiffOn` on `[0, ∞)`, which is enough at order one because only `f(0)`
(the term `k = 0`) occurs and `f'` is computed on `(0, ∞)`. -/
theorem laplace_caputoDeriv_order_one (α : ℝ) (f : ℝ → ℝ) (s : ℂ)
    (hsmooth : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) f (Ici (0 : ℝ)))
    (hexp : ∃ M T : ℝ, 0 < M ∧ 0 < T ∧ ∀ t ≥ T, |f t| ≤ M * Real.exp (α * t))
    (hexpn : ∃ M T : ℝ, 0 < M ∧ 0 < T ∧ ∀ t ≥ T, |iteratedDeriv 1 f t| ≤ M * Real.exp (α * t))
    (hsα : α < s.re) (hs0 : 0 < s.re) :
    laplace (FractionalCalc.caputoDeriv 0 1 f) s =
      s ^ ((1 : ℝ) : ℂ) * laplace f s -
        Finset.sum (Finset.range 1) (fun k => s ^ ((1 : ℝ) - k - 1 : ℂ) * Complex.ofReal (iteratedDeriv k f (0 : ℝ))) := by sorry

end LefebvreVariations
