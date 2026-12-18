-- Prove2me | Theorems.hex_70.hex_c9.Thm_MatDiffQ_eq_B12_B27
-- name    : MatDiffQ.eq_B12_B27
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:30.998643+00:00
-- url     : https://prove2.me/theorems/70c925b7-fcf2-58b1-bbb6-3d8dafa9f354
-- title:
--   Eqs. (B12), (B27) (with (B14)) — time-dependent solution formula, splitting and history-state reduction
-- statement:
--   Let $A,B,C$ be continuous on $[0,T]$, $D$ constant and $W_A,W_B$ the transition matrices ((B6)-(B7)). Then (B12) $X(s)=W_A(s,0)^\dagger DW_B(s,0)+\int_0^sd\sigma\,W_A(s,\sigma)^\dagger C(\sigma)W_B(s,\sigma)$ satisfies $X(0)=D$ and $\dot X(s)=A^\dagger(s)X(s)+X(s)B(s)+C(s)$ on $[0,T]$; (B14) for $M\ge1$, $h=T/M$, $t_m=mh$: $\int_0^Tds\,W_A(T,s)^\dagger C(s)W_B(T,s)=\sum_{m<M}W_A(T,t_{m+1})^\dagger I_C(t_m)W_B(T,t_{m+1})$; (B27) for $M,R\ge1$ and $N_A,N_B>0$: $\langle\phi|X(T)|\psi\rangle=\sqrt{N_AN_B}\langle\tilde\phi_{\rm hist}|I_{C,D}|\tilde\psi_{\rm hist}\rangle$ with the normalized reverse-order history states (B15)-(B16) and $I_{C,D}$ of (B26).
--
--   Differences from the source:
--   - encoding: W_A(t,s) = T̃ e^{∫_s^t A} (anti-time-ordered exponential, (B6), (B8)) → any family W with W(s,s) = 1 and ∂_t W(t,s) = W(t,s) A(t) on [0,T]² (`IsTransition`); reason: the ODE (B6) has exactly one solution for continuous A; quantifying over it is the same object
--   - encoding: (B27) for normalized states → under N_A, N_B > 0; reason: the states (B15)-(B16) are defined only when the norms are positive
--   - generalization: M ∼ max{a,b}t, R ∼ µd/c → every M, R ≥ 1; reason: the identities do not use the choice
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Eqs. (B12), (B27) (time-dependent solution and reduction), p. 29

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_b3.hex_48.Def_MatDiffQ_TimeDep

open scoped Matrix

namespace MatDiffQ

/-- **Eqs. (B12), (B14), (B27)** (arXiv:2605.16195v1, pp. 29-31). Let `A, B, C` be continuous on
`[0,T]`, `D` constant, and `W_A, W_B` the transition matrices of (B6)-(B7)
(`∂_t W_A(t,s) = W_A(t,s) A(t)`, `W_A(s,s) = 1`). Then
(B12) `X(s) = W_A(s,0)† D W_B(s,0) + ∫₀ˢ dσ W_A(s,σ)† C(σ) W_B(s,σ)` satisfies `X(0) = D` and
`dX/ds = A†(s) X + X B(s) + C(s)` on `[0,T]` (Eq. (B1));
(B14) for `M ≥ 1`, `h = T/M`, `t_m = mh`:
`∫₀ᵀ ds W_A(T,s)† C(s) W_B(T,s) = ∑_{m<M} W_A(T,t_{m+1})† I_C(t_m) W_B(T,t_{m+1})`;
(B27) for `M, R ≥ 1` and `N_A, N_B > 0`:
`⟨ϕ|X(T)|ψ⟩ = √(N_A N_B) ⟨ϕ̃_hist| I_{C,D} |ψ̃_hist⟩`, with the normalized reverse-order history
states (B15)-(B16) and `I_{C,D}` of (B26). -/
theorem eq_B12_B27 {ι : Type} [Fintype ι] [DecidableEq ι] (A B C : ℝ → Matrix ι ι ℂ)
    (D : Matrix ι ι ℂ) (T : ℝ) (hT : 0 ≤ T) (hA : MatContOn A (Set.Icc 0 T))
    (hB : MatContOn B (Set.Icc 0 T)) (hC : MatContOn C (Set.Icc 0 T))
    (WA WB : ℝ → ℝ → Matrix ι ι ℂ) (hWA : IsTransition A T WA) (hWB : IsTransition B T WB) :
    solXT C D WA WB 0 = D ∧
    (∀ s ∈ Set.Icc 0 T, ∀ i j, HasDerivWithinAt (fun u => solXT C D WA WB u i j)
      (((A s)ᴴ * solXT C D WA WB s + solXT C D WA WB s * B s + C s) i j) (Set.Icc 0 T) s) ∧
    (∀ M : ℕ, 1 ≤ M →
      matInt (fun s => (WA T s)ᴴ * C s * WB T s) 0 T =
        ∑ m ∈ Finset.range M, (WA T ((m + 1) * (T / M)))ᴴ * ICT C WA WB (T / M) m *
          WB T ((m + 1) * (T / M))) ∧
    (∀ (M R : ℕ) (ϕ ψ : ι → ℂ), 1 ≤ M → 1 ≤ R →
      0 < normHistT WA T M R ϕ → 0 < normHistT WB T M R ψ →
      braket ϕ (solXT C D WA WB T) ψ =
        (Real.sqrt (normHistT WA T M R ϕ * normHistT WB T M R ψ) : ℂ) *
          (star (((Real.sqrt (normHistT WA T M R ϕ))⁻¹ : ℂ) • histRev WA T M R ϕ) ⬝ᵥ
            (IbigT C D WA WB T M R *ᵥ
              (((Real.sqrt (normHistT WB T M R ψ))⁻¹ : ℂ) • histRev WB T M R ψ)))) := by sorry

end MatDiffQ
