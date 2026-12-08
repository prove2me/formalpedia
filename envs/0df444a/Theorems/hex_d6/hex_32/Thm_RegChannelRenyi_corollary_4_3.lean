-- Prove2me | Theorems.hex_d6.hex_32.Thm_RegChannelRenyi_corollary_4_3
-- name    : RegChannelRenyi.corollary_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:48:42.435681+00:00
-- url     : https://prove2.me/theorems/d6328b45-e7fe-5232-9ac6-71caa01aa3e6
-- title:
--   Corollary 4.3 (channel AEP): (1/n) D^{ε,≤}_max(E^{⊗n}‖F^{⊗n}) → D^∞(E‖F), smoothing over CPTN maps in the generalized diamond norm
-- statement:
--   Let $E,F\in\mathrm{CPTP}(A,B)$ and $\varepsilon\in(0,1)$. Then $\lim_{n\to\infty}\frac1nD^{\varepsilon,\le}_{\max}(E^{\otimes n}\|F^{\otimes n})=D^\infty(E\|F)$ (147), where $D^{\varepsilon,\le}_{\max}(E\|F)=\inf\{D_{\max}(E'\|F):E'\in\mathrm{CPTN},\ \|E-E'\|_{\diamond,+}\le\varepsilon\}$ (145) with the generalized diamond norm (146).
--
--   Differences from the source:
--   - encoding: channel D_max(E‖F) → D_max(J_E‖J_F) of the unnormalized Choi matrices; reason: the paper's identity D_max(E‖F) = D_max(J_E‖J_F) (p. 3)
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
--   - encoding: suprema over finite reference systems R of unrestricted dimension and pure inputs |ψ⟩_RA → R = ℂ^{k+1} for k : ℕ and unit vectors ψ on Fin (k+1) × a; reason: every finite-dimensional R is isomorphic to some ℂ^{k+1}; R = 0 contributes nothing
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Corollary 4.3, p. 16

import Mathlib
import Definitions.hex_23.hex_4c.Def_RegChannelRenyi_Applications

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Corollary 4.3 (Channel AEP, arXiv:2609.29885v1, p. 16): for `E, F ∈ CPTP(A,B)` and
`ε ∈ (0,1)`, `lim (1/n) D^{ε,≤}_max(E^{⊗n}‖F^{⊗n}) = D^∞(E‖F)` (147), the smoothing being over
completely positive trace-non-increasing maps in the generalized diamond norm (146). -/
theorem corollary_4_3 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E F : MatrixMap a b ℂ)
    (hE : IsCPTP E) (hF : IsCPTP F) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ => (((1 : ℝ) / n : ℝ) : EReal) * dmaxCPTN ε (tensorPow E n) (tensorPow F n))
      atTop (𝓝 (regRelEnt E F)) := by sorry

end RegChannelRenyi
