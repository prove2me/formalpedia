-- Prove2me | Theorems.hex_93.hex_f7.Thm_MultiQHT_theorem_A_1
-- name    : MultiQHT.theorem_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:04:56.229567+00:00
-- url     : https://prove2.me/theorems/93f7e080-2386-5e26-aa88-30767e0cd16e
-- title:
--   Theorem A.1 — quantum union bound $\operatorname{Tr}[\Pi_m\cdots\Pi_1\rho\Pi_1\cdots\Pi_m]\ge\operatorname{Tr}\rho-4\sum_t\operatorname{Tr}[(\mathbf1-\Pi_t)\rho]$ for non-normalized $\rho$
-- statement:
--   Let $\rho$ be a positive semidefinite trace-class operator on a separable, possibly infinite-dimensional Hilbert space, and let $\Pi_1,\dots,\Pi_m$ be orthogonal projections, not assumed pairwise orthogonal. Then
--   $$\operatorname{Tr}[\Pi_m\cdots\Pi_1\,\rho\,\Pi_1\cdots\Pi_m]\ge\operatorname{Tr}[\rho]-4\sum_{t=1}^m\operatorname{Tr}[(\mathbf1-\Pi_t)\rho].$$
--
--   Differences from the source:
--   - encoding: trace-class operators and Tr on a separable Hilbert space; Tr of a real quantity → published IsModulusTraceClass and basisOperatorTrace (scalar field ℂ); real quantities as the real part of the trace; reason: the basis trace is the trace on trace-class operators and is basis independent; every trace compared is real; same instances
--   - encoding: projections Π_1, …, Π_m and the product Π_m⋯Π_1 → proj : Fin m → H →L[ℂ] H with IsStarProjection (self-adjoint idempotent), K_0 = (List.ofFn proj).reverse.prod and K_0† = star K_0; reason: Appendix A takes orthogonal projections; the reversed list product is Π_m⋯Π_1 and its adjoint is Π_1⋯Π_m; same instances
-- source:
--   arXiv:2606.06246v1, Theorem A.1, p. 20

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_db.hex_3b.Def_MultiQHT_UnionBound

open QAlgorithms.Papers.Independent.Next46.P02

/-!
Theorem A.1 of H.-C. Cheng and P.-C. Liu, arXiv:2606.06246v1, p. 20: the quantum union bound
with constant 4 for a non-normalized positive semidefinite trace-class `ρ` and projections
`Π_1, …, Π_m` (orthogonal projections, i.e. self-adjoint idempotents; not assumed pairwise
orthogonal) on a separable, possibly infinite-dimensional Hilbert space.
-/

namespace MultiQHT

/-- Theorem A.1 (164): `Tr[Π_m ⋯ Π_1 ρ Π_1 ⋯ Π_m] ≥ Tr[ρ] − 4 Σ_{t=1}^m Tr[(1 − Π_t) ρ]`
(`proj t` is `Π_{t+1}`; `K_0 = krausZero proj = Π_m ⋯ Π_1` and `K_0† = Π_1 ⋯ Π_m`). -/
theorem theorem_A_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (ρ : H →L[ℂ] H) (hρ : 0 ≤ ρ) (hρtr : IsModulusTraceClass ρ)
    {m : ℕ} (proj : Fin m → H →L[ℂ] H) (hproj : ∀ t, IsStarProjection (proj t)) :
    (basisOperatorTrace ρ).re - 4 * ∑ t, (basisOperatorTrace ((1 - proj t) * ρ)).re ≤
      (basisOperatorTrace (krausZero proj * ρ * star (krausZero proj))).re := by sorry

end MultiQHT
