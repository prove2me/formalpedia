-- Prove2me | Theorems.hex_4e.hex_41.Thm_RegChannelRenyi_lemma_3_11
-- name    : RegChannelRenyi.lemma_3_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:57:36.542139+00:00
-- url     : https://prove2.me/theorems/4e416864-6d6a-55c0-ac39-31efbf61db43
-- title:
--   Lemma 3.11: q_s(S,ρ) ≤ C_0 + s l²/(2(1−s)) for S ≥ 1 with tr[ρF*_R(S)] ≤ M, l = 1 + max{D_max(E‖F) + log M, 0}
-- statement:
--   Let $E,F\in\mathrm{CPTP}(A,B)$, $s\in(0,1)$, $R$ a finite reference, $\rho\in S(RA)$, and suppose $S\ge1$ and $\operatorname{tr}[\rho F^*_R(S)]\le M$. With $l=1+\max\{D_{\max}(E\|F)+\log M,0\}$, $q_s(S,\rho)\le C_0(E,F)+\frac{s\,l^2}{2(1-s)}$ (83), in $[-\infty,+\infty]$ ($l=+\infty$ and the bound is trivial if $D_{\max}(E\|F)=+\infty$).
--
--   Differences from the source:
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
--   - encoding: channel D_max(E‖F) → D_max(J_E‖J_F) of the unnormalized Choi matrices; reason: the paper's identity D_max(E‖F) = D_max(J_E‖J_F) (p. 3)
--   - encoding: C_0 → C_0(E,F); reason: the only C_0 in scope
--   - encoding: S ≥ 1 → S − 1 positive semidefinite; reason: Loewner order
--   - encoding: the standing assumption J_E ≪ J_F (p. 3) → not assumed; the bound is stated in EReal; reason: if D_max(E‖F) = +∞ then l = +∞ and the right side is +∞, so the statement covers both cases
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Lemma 3.11, p. 9

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Lemma 3.11 (arXiv:2609.29885v1, p. 9): for `E, F ∈ CPTP(A,B)`, `s ∈ (0,1)`, `ρ ∈ S(RA)`,
`S ≥ 1` with `tr[ρ F*_R(S)] ≤ M`, and `l = 1 + max{D_max(E‖F) + log M, 0}`,
`q_s(S,ρ) ≤ C_0 + s l² / (2(1−s))` (83) (in `EReal`; `l = +∞` if `D_max(E‖F) = +∞`). -/
theorem lemma_3_11 {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype r] [DecidableEq r] (E F : MatrixMap a b ℂ) (hE : IsCPTP E) (hF : IsCPTP F)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ρ : Matrix (r × a) (r × a) ℂ) (hρ : IsDensity ρ)
    (S : Matrix (r × b) (r × b) ℂ) (hS : (S - 1).PosSemidef) (M : ℝ)
    (hM : (ρ * adjointMap (idTensor r F) S).trace.re ≤ M) :
    let l : EReal := 1 + max (channelDmax E F + ((Real.log M : ℝ) : EReal)) 0
    ((qfun E F s S ρ : ℝ) : EReal) ≤ Cvar E F 0 + ((s / (2 * (1 - s)) : ℝ) : EReal) * (l * l) := by sorry

end RegChannelRenyi
