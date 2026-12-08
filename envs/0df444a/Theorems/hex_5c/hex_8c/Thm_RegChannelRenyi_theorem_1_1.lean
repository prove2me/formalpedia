-- Prove2me | Theorems.hex_5c.hex_8c.Thm_RegChannelRenyi_theorem_1_1
-- name    : RegChannelRenyi.theorem_1_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:21.432731+00:00
-- url     : https://prove2.me/theorems/5c8c8126-329a-56d8-92b6-6ef2c0f2cf88
-- title:
--   Theorem 1.1: lim_{α↓1} D^∞_α(E‖F) = D^∞(E‖F) for E completely positive trace preserving and F completely positive
-- statement:
--   Let $E$ be a completely positive and trace-preserving map and $F$ a completely positive map from $L(A)$ to $L(B)$ ($A,B$ finite-dimensional). Then $\lim_{\alpha\downarrow1}D^\infty_\alpha(E\|F)=D^\infty(E\|F)$ (1), where $D^\infty_\alpha(E\|F)=\sup_{n\ge1}\frac1nD_\alpha(E^{\otimes n}\|F^{\otimes n})$ is the regularized sandwiched channel Rényi divergence, $D_\alpha(E\|F)=\sup_{|\psi\rangle_{RA}}D_\alpha(E_R(\psi)\|F_R(\psi))$, and $D^\infty$ is the same with the relative entropy; the values lie in $[-\infty,+\infty]$ (both sides are $+\infty$ when $J_E\not\ll J_F$).
--
--   Differences from the source:
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
--   - encoding: suprema over finite reference systems R of unrestricted dimension and pure inputs |ψ⟩_RA → R = ℂ^{k+1} for k : ℕ and unit vectors ψ on Fin (k+1) × a; reason: every finite-dimensional R is isomorphic to some ℂ^{k+1}; R = 0 contributes nothing
--   - encoding: D^∞_α = lim_n (1/n) D_α(E^{⊗n}‖F^{⊗n}) = sup_{n≥1} (8) → defined as sup_{n≥1}; reason: the paper states the limit equals the supremum (Fekete); the definition uses the stated value
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Theorem 1.1, p. 1

import Mathlib
import Definitions.hex_4d.hex_5f.Def_RegChannelRenyi_ChannelDiv

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Theorem 1.1 (arXiv:2609.29885v1, p. 1): for `E` completely positive and trace preserving
and `F` completely positive, `lim_{α↓1} D^∞_α(E‖F) = D^∞(E‖F)` (in `[−∞, +∞]`). -/
theorem theorem_1_1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E F : MatrixMap a b ℂ)
    (hE : IsCPTP E) (hF : F.IsCompletelyPositive) :
    Tendsto (fun α : ℝ => regDiv α E F) (𝓝[>] 1) (𝓝 (regRelEnt E F)) := by sorry

end RegChannelRenyi
