-- Prove2me | Theorems.hex_c9.hex_23.Thm_RegChannelRenyi_equation_3
-- name    : RegChannelRenyi.equation_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:19.317686+00:00
-- url     : https://prove2.me/theorems/c9232412-19fb-51c2-b0f0-061ed358e9b6
-- title:
--   Equation (3): lim_{α↑1} D^∞_α(E‖F) = D^∞(E‖F) for E CPTP and F CP
-- statement:
--   Let $E$ be a completely positive and trace-preserving map and $F$ a completely positive map from $A$ to $B$. Then $\lim_{\alpha\uparrow1}D^\infty_\alpha(E\|F)=D^\infty(E\|F)$ (3), in $[-\infty,+\infty]$, where for $\alpha\in[\frac12,1)$ the sandwiched Rényi divergence is $D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log\operatorname{tr}[(\sigma^{\frac{1-\alpha}{2\alpha}}\rho\,\sigma^{\frac{1-\alpha}{2\alpha}})^\alpha]$ (and $+\infty$ when the trace vanishes).
--
--   Differences from the source:
--   - reading: D_α defined in (4) only for α ∈ (1, ∞) → for α ∈ [1/2, 1): the same formula without support condition, +∞ when the trace vanishes ([35]); reason: (3) takes α ↑ 1 and the introduction fixes the family α ∈ [1/2, ∞) of [35]
--   - reading: E, F of the surrounding text (Theorem 1.1: E CPTP, F CP; Appendix A writes CPTP maps) → E CPTP, F completely positive; reason: (3) continues the discussion of Theorem 1.1 on p. 2; F CP contains the CPTP case of Appendix A
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
--   - encoding: suprema over finite reference systems R of unrestricted dimension and pure inputs |ψ⟩_RA → R = ℂ^{k+1} for k : ℕ and unit vectors ψ on Fin (k+1) × a; reason: every finite-dimensional R is isomorphic to some ℂ^{k+1}; R = 0 contributes nothing
--   - encoding: D^∞_α = lim_n (1/n) D_α(E^{⊗n}‖F^{⊗n}) = sup_{n≥1} (8) → defined as sup_{n≥1}; reason: the paper states the limit equals the supremum (Fekete); the definition uses the stated value
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Equation (3), p. 2

import Mathlib
import Definitions.hex_4d.hex_5f.Def_RegChannelRenyi_ChannelDiv

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Equation (3) (arXiv:2609.29885v1, p. 2; Appendix A, p. 20): for `E` completely positive and
trace preserving and `F` completely positive, `lim_{α↑1} D^∞_α(E‖F) = D^∞(E‖F)`. -/
theorem equation_3 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E F : MatrixMap a b ℂ)
    (hE : IsCPTP E) (hF : F.IsCompletelyPositive) :
    Tendsto (fun α : ℝ => regDiv α E F) (𝓝[<] 1) (𝓝 (regRelEnt E F)) := by sorry

end RegChannelRenyi
