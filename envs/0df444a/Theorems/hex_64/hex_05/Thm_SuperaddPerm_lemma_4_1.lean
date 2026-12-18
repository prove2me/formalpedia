-- Prove2me | Theorems.hex_64.hex_05.Thm_SuperaddPerm_lemma_4_1
-- name    : SuperaddPerm.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:32:41.365754+00:00
-- url     : https://prove2.me/theorems/640511a4-d968-573c-973f-b6f6d7be77bb
-- title:
--   Lemma 4.1 — support functions as shifted operator norms: $h_\Gamma(A)=\max\operatorname{spec}\Gamma(A)=\|1+\Gamma(A)\|-1$
-- statement:
--   Let $\Gamma:M_k\to\mathcal A$ be a unital completely positive map into a unital C*-algebra, with output body $O_\Gamma$. If $A=A^*\in M_k$ and $\|A\|\le1$, then
--
--   $$h_\Gamma(A)=\max\operatorname{spec}(\Gamma(A))=\|1_{\mathcal A}+\Gamma(A)\|-1,\qquad(135)$$
--
--   where $h_\Gamma(A)=\max_{\rho\in O_\Gamma}\operatorname{Tr}(A\rho)$ and $\mathcal A\neq0$.
--
--   Differences from the source:
--   - encoding: M_k as a C*-algebra, UCP maps, states, ‖A‖ → CStarMatrix (Fin k) (Fin k) ℂ with Mathlib's CompletelyPositiveMap and Γ(1) = 1; states ω with ω(a*a) ≥ 0, ω(1) = 1; ‖A‖ the operator norm on ℂ^k; max spec as sSup of the real spectrum; reason: Mathlib's C*-matrix structure is the standard one on M_k; same objects
--   - encoding: a unital C*-algebra 𝒜 → a unital C*-algebra with 1 ≠ 0 (Nontrivial 𝒜); reason: max spec(Γ(A)) in (135) presupposes a nonempty spectrum, which fails only on the zero algebra, where no state exists, sSup ∅ = 0 and ‖1 + Γ(A)‖ − 1 = −1; the condition only excludes this undefined case
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Lemma 4.1, p. 21

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics

set_option autoImplicit false

namespace SuperaddPerm

open Matrix
open scoped ComplexOrder

/-- Lemma 4.1 (Support functions as shifted operator norms), arXiv:2608.25961v2, p. 21. Let
`Γ : M_k → 𝒜` be a unital completely positive map into a unital C*-algebra, with output body
`O_Γ`. If `A = A* ∈ M_k` and `‖A‖ ≤ 1`, then
`h_Γ(A) = max spec(Γ(A)) = ‖1_𝒜 + Γ(A)‖ − 1` (135), where `h_Γ(A) = max_{ρ ∈ O_Γ} Tr(Aρ)`.
`𝒜` is nonzero (`Nontrivial`): on the zero algebra the spectrum is empty, `max spec` is undefined,
and `‖1 + Γ(A)‖ − 1 = −1`. -/
theorem lemma_4_1 {k : ℕ} {𝒜 : Type*} [CStarAlgebra 𝒜] [Nontrivial 𝒜] [PartialOrder 𝒜]
    [StarOrderedRing 𝒜]
    (Γ : CompletelyPositiveMap (CStarMatrix (Fin k) (Fin k) ℂ) 𝒜) (hΓ : Γ.toLinearMap 1 = 1)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) (hA₁ : opNorm A ≤ 1) :
    supportFn (cstarOutputBody Γ.toLinearMap) A =
        sSup (spectrum ℝ (Γ.toLinearMap (CStarMatrix.ofMatrix A))) ∧
    sSup (spectrum ℝ (Γ.toLinearMap (CStarMatrix.ofMatrix A))) =
        ‖(1 : 𝒜) + Γ.toLinearMap (CStarMatrix.ofMatrix A)‖ - 1 := by sorry

end SuperaddPerm
