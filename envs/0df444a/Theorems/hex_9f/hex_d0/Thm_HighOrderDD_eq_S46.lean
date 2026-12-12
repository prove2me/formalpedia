-- Prove2me | Theorems.hex_9f.hex_d0.Thm_HighOrderDD_eq_S46
-- name    : HighOrderDD.eq_S46
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:57.348573+00:00
-- url     : https://prove2.me/theorems/9fd03ffb-7359-588a-ab13-a307b6827830
-- title:
--   Eqs. (S43)-(S46) (exact filter-function notches at any finite set of frequencies with at most $3(2M+1)$ cuts)
-- statement:
--   Fix $T\in\mathbb R$ and frequencies $\omega_1,\dots,\omega_M\in\mathbb R$. There are $L\le3(2M+1)$ cut points $0<\tau_1<\cdots<\tau_L<1$ and an assignment of the segments $[0,\tau_1),\dots,[\tau_L,1]$ to the single-qubit Pauli sectors $g\in\{I,X,Y,Z\}$ such that the switching functions $y_\alpha(\tau)=\gamma_\alpha(g)$ on the sector labelled $g$ ($g^\dagger\sigma_\alpha g=\gamma_\alpha(g)\sigma_\alpha$, Eq. (S44)) satisfy, for every $\alpha\in\{x,y,z\}$,
--   $$\int_0^1 y_\alpha(\tau)\,d\tau=0,\qquad\int_0^1 y_\alpha(\tau)\cos(\omega_rT\tau)\,d\tau=0,\qquad\int_0^1 y_\alpha(\tau)\sin(\omega_rT\tau)\,d\tau=0\quad(r=1,\dots,M)\quad\text{(S45)},$$
--   and hence $Y_\alpha(\omega_r,T)=0$ and $F_{\alpha\beta}(\omega_r,T)=0$ for all $\alpha,\beta\in\{x,y,z\}$ and all $r$ (Eq. (S46)). One partition and one labelling serve all $\alpha$ and all $r$.
--
--   Differences from the source:
--   - generalization: a finite target set Ω = {ω_1, …, ω_M} ⊂ ℝ → a list ω : Fin M → ℝ, repetitions allowed; reason: every finite set of size M is such a list; lists with repeats are extra instances
--   - encoding: Pauli sectors g ∈ {I,X,Y,Z} and α ∈ {x,y,z} → indices Fin 4 (0,1,2,3 = I,X,Y,Z) into the published pauli1; α ranges over the indices a ≠ 0; γ_α(g) = conjSign; reason: same sectors and signs
--   - encoding: a partition of [0,1] using at most L ≤ 3(2M+1) cuts → strictly increasing interior cut points in (0,1), L ≤ 3(2M+1), adjacent segments may share a sector; reason: cuts at 0 or 1 or coinciding cuts bound empty pieces and can be dropped; the cut count only decreases
--   - generalization: a total evolution time T (T > 0) and a target set of M ≥ 1 frequencies → any T ∈ ℝ and any M ∈ ℕ (M = 0 allowed); reason: the paper's instances are among them; T ≤ 0 and M = 0 are extra instances
-- source:
--   Kim and Marvian, arXiv:2602.05343v2, Supplemental Material, Eqs. (S41)-(S46), SM p. 5 (PDF 14)

import Mathlib
import Definitions.hex_a3.hex_56.Def_HighOrderDD_Switching
import Definitions.hex_7d.hex_d2.Def_HighOrderDD_Filter
import Definitions.hex_41.hex_e4.Def_QThermalClassical_pauliOp

set_option autoImplicit false

open QThermalClassical

namespace HighOrderDD

/-- **Eqs. (S43)-(S46)** (arXiv:2602.05343v2, Supplemental Material, SM p. 5). For every total
time `T` and every finite list of frequencies `ω_1, …, ω_M` there are at most `3(2M + 1)`
interior cuts `0 < τ_1 < ⋯ < τ_L < 1` and labels in the single-qubit Pauli sectors
`{I, X, Y, Z}` (indices `0, 1, 2, 3`) of the resulting segments such that the switching
functions `y_α` (`α ∈ {x, y, z}`, `g† σ_α g = y_α σ_α`) satisfy `∫_0^1 y_α = 0`,
`∫_0^1 y_α(τ) cos(ω_r T τ) dτ = 0` and `∫_0^1 y_α(τ) sin(ω_r T τ) dτ = 0` (Eq. (S45)), and hence
`Y_α(ω_r, T) = 0` and `F_{αβ}(ω_r, T) = 0` for all `α, β ∈ {x, y, z}` and all `r` (Eq. (S46)). -/
theorem eq_S46 (T : ℝ) (M : ℕ) (ω : Fin M → ℝ) :
    ∃ L : ℕ, L ≤ 3 * (2 * M + 1) ∧ ∃ τ : Fin L → ℝ, IsPulseTimes τ ∧
      ∃ lab : Fin (L + 1) → Fin 4,
        (∀ a : Fin 4, a ≠ 0 →
          ∫ t in (0 : ℝ)..1, switchingFn τ (fun ℓ => pauli1 (lab ℓ)) (pauli1 a) t = 0) ∧
        (∀ a : Fin 4, a ≠ 0 → ∀ r : Fin M,
          (∫ t in (0 : ℝ)..1,
              switchingFn τ (fun ℓ => pauli1 (lab ℓ)) (pauli1 a) t * Real.cos (ω r * T * t)) = 0 ∧
          (∫ t in (0 : ℝ)..1,
              switchingFn τ (fun ℓ => pauli1 (lab ℓ)) (pauli1 a) t * Real.sin (ω r * T * t)) = 0) ∧
        (∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → ∀ r : Fin M,
          controlAmp (switchingFn τ (fun ℓ => pauli1 (lab ℓ)) (pauli1 a)) (ω r) T = 0 ∧
          filterFn (switchingFn τ (fun ℓ => pauli1 (lab ℓ)) (pauli1 a))
            (switchingFn τ (fun ℓ => pauli1 (lab ℓ)) (pauli1 b)) (ω r) T = 0) := by sorry

end HighOrderDD
