-- Prove2me | Theorems.hex_65.hex_2d.Thm_HighOrderDD_eq_22
-- name    : HighOrderDD.eq_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:58.354214+00:00
-- url     : https://prove2.me/theorems/652d983b-5c69-5384-904e-f997c3db154c
-- title:
--   Eqs. (21)-(22) (second Magnus term $\|\Omega_2(T)\|\le\frac12\int\!\int\|[\widetilde H(t_1),\widetilde H(t_2)]\|\le\frac12J^2T^2$)
-- statement:
--   Let $A$ be a complex Banach algebra, $T>0$ and $\widetilde H:[0,T]\to A$ (strongly) measurable with $\|\widetilde H(t)\|\le J$. The second Magnus term $\Omega_2(T)=-\frac12\int_0^Tdt_1\int_0^{t_1}dt_2\,[\widetilde H(t_1),\widetilde H(t_2)]$ obeys
--   $$\|\Omega_2(T)\|\le\frac12\int_0^Tdt_1\int_0^{t_1}dt_2\,\|[\widetilde H(t_1),\widetilde H(t_2)]\|\le\frac12J^2T^2.$$
--
--   Differences from the source:
--   - reading: Ω_2(T), "the second Magnus term" (definition not printed) → Ω_2(T) = ½(−i)² ∫_0^T dt_1 ∫_0^{t_1} dt_2 [H̃(t_1), H̃(t_2)]; reason: the standard second Magnus term of 𝒯exp(−i∫H̃), consistent with (21)
--   - generalization: bounded operators on ℂ^{2^n} ⊗ H_B and H̃(t) = U_0†(t) H_SB U_0(t) with ‖H̃(t)‖ = J → any complex Banach algebra A and any strongly measurable H̃ on [0,T] with ‖H̃(t)‖ ≤ J; reason: the paper H̃ is an instance; (21)-(22) use only ‖[A,B]‖ ≤ 2‖A‖‖B‖ and the norm bound
--   - generalization: "Assume that the Magnus expansion … converges" → no convergence hypothesis; reason: Ω_2(T) is a plain double integral
-- source:
--   Kim and Marvian, arXiv:2602.05343v2, End Matter, Eqs. (21)-(22), p. 8

import Mathlib
import Definitions.hex_e7.hex_98.Def_HighOrderDD_Magnus

set_option autoImplicit false

open MeasureTheory

namespace HighOrderDD

/-- **Eqs. (21)-(22)** (arXiv:2602.05343v2, End Matter, p. 8). If `‖H̃(t)‖ ≤ J` on `[0, T]`, the
second Magnus term obeys
`‖Ω_2(T)‖ ≤ ½ ∫_0^T dt_1 ∫_0^{t_1} dt_2 ‖[H̃(t_1), H̃(t_2)]‖ ≤ ½ J² T²`. -/
theorem eq_22 {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (J T : ℝ) (hT : 0 < T) (Ht : ℝ → A)
    (hmeas : AEStronglyMeasurable Ht (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖Ht t‖ ≤ J) :
    ‖magnusTwo Ht T‖ ≤
        (1 / 2) * ∫ t₁ in (0 : ℝ)..T, ∫ t₂ in (0 : ℝ)..t₁, ‖Ht t₁ * Ht t₂ - Ht t₂ * Ht t₁‖ ∧
      (1 / 2) * (∫ t₁ in (0 : ℝ)..T, ∫ t₂ in (0 : ℝ)..t₁, ‖Ht t₁ * Ht t₂ - Ht t₂ * Ht t₁‖) ≤
        (1 / 2) * J ^ 2 * T ^ 2 := by sorry

end HighOrderDD
