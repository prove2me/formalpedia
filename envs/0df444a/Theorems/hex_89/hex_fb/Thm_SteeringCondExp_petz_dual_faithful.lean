-- Prove2me | Theorems.hex_89.hex_fb.Thm_SteeringCondExp_petz_dual_faithful
-- name    : SteeringCondExp.petz_dual_faithful
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:23.864102+00:00
-- url     : https://prove2.me/theorems/89fb1c23-7411-5a3f-9acf-5cbc95c269f8
-- title:
--   Faithfulness of the Petz dual (Sec. 2.1, Eq. (21)) — the Petz dual is faithful when $\omega$ is
-- statement:
--   Let $\alpha:(N,\varphi)\to(M,\omega)$ be a state-preserving normal unital positive map between JBW\*-algebras with $\varphi$ faithful, and let $\beta:(M,\omega)\to(N,\varphi)$ be its Petz dual, $s_\omega(x,\alpha(y))=s_\varphi(\beta(x),y)$ (Eqs. (18), (20)). If $\omega$ is faithful, then $\beta$ is a faithful map: $0\le x$ and $\beta(x)=0$ imply $x=0$.
--
--   Differences from the source:
--   - encoding: JBW*-algebra with separable predual [58] → JBWStarAlgebra: complex Banach Jordan *-algebra with unit, JB*-norm axioms and a closed separable subspace of the dual whose evaluation map is a bijective isometry onto the dual of that subspace; reason: a JBW*-algebra is a JB*-algebra that is a dual Banach space; its predual is unique
--   - encoding: normal (ultraweakly continuous) map between JBW*-algebras → f ∘ α ∈ N_* for every f ∈ M_* (IsNormalMap); reason: a bounded map is weak*-continuous iff its adjoint preserves the preduals; positive unital maps are bounded
--   - encoding: Petz dual β = Γ_ϕ⁻¹ ∘ α_* ∘ Γ_ω (18) built from the self-polar forms s_ω, s_ϕ [63, 64] → IsPetzDual α β ϕ ω: there are self-polar forms s_ω, s_ϕ with Γ(1) = ω, ϕ such that s_ω(x, α y) = s_ϕ(β x, y) (20); reason: existence and uniqueness of self-polar forms are quoted by the paper [63, 64]; with them (20) characterizes the Petz dual
-- source:
--   arXiv:2608.10783v1, Faithfulness of the Petz dual (Sec. 2.1, Eq. (21)), p. 10 (PDF page 10)

import Mathlib
import Definitions.hex_01.hex_c3.Def_SteeringCondExp_JBWStar

open SteeringCondExp.JBWStarAlgebra
open scoped ComplexOrder

namespace SteeringCondExp

/-- Faithfulness of the Petz dual (arXiv:2608.10783v1, Sec. 2.1, Eqs. (18)-(21), p. 10): let
`α : (N, ϕ) → (M, ω)` be a state-preserving normal unital positive map between JBW*-algebras with
`ϕ` faithful, and let `β : (M, ω) → (N, ϕ)` be its Petz dual, `s_ω(x, α(y)) = s_ϕ(β(x), y)`.
If `ω` is faithful, then `β` is a faithful map: `0 ≤ x`, `β(x) = 0` imply `x = 0`. -/
theorem petz_dual_faithful {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [StarAddMonoid N] [StarModule ℂ N] [JBWStarAlgebra N]
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    [StarAddMonoid M] [StarModule ℂ M] [JBWStarAlgebra M]
    (ϕ : N → ℂ) (ω : M → ℂ) (hϕ : IsNormalState ϕ) (hω : IsNormalState ω)
    (hϕf : IsFaithfulFun ϕ) (hωf : IsFaithfulFun ω)
    (α : N →ₗ[ℂ] M) (hα : IsNUP α) (hαs : IsStatePreserving α ϕ ω)
    (β : M →ₗ[ℂ] N) (hβ : IsPetzDual α β ϕ ω) :
    IsFaithfulMap β := by sorry

end SteeringCondExp
