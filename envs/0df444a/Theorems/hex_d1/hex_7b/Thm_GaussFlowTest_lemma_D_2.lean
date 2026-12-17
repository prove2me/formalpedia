-- Prove2me | Theorems.hex_d1.hex_7b.Thm_GaussFlowTest_lemma_D_2
-- name    : GaussFlowTest.lemma_D_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:25:29.613314+00:00
-- url     : https://prove2.me/theorems/d17b6cac-c6a6-582f-9648-ce6444399b6e
-- title:
--   Lemma D.2 — at a closest target, the deviation $\eta$ is orthogonal to every first-order change $v$ with $iv$ also allowed
-- statement:
--   Let $T$ be a phase-invariant family of unit vectors, $g\in T$ a closest target to $\psi$ and $\psi=\sqrt{1-d^2}\,g+d\,\eta$ with $\langle g,\eta\rangle=0$, $\|\eta\|=1$, $0<d<1$ (D.10)-(D.11). If $\langle g,v\rangle=0$ and both $v$ and $iv$ are velocities at $t=0$ of curves $g(t)\in T$ with $g(0)=g$ (D.12), then $\langle v,\eta\rangle=0$ (D.13).
--
--   Differences from the source:
--   - encoding: Hilbert space $H$ and $H^{\otimes q}$ → $\ell^2(\iota)$ and $\ell^2(\mathrm{Fin}\,q\to\iota)$, copies 0-based, projectors given by their closed ranges; reason: every Hilbert space has an orthonormal basis; same instances
--   - generalization: curves $g(t)=g+tv+O(t^2)$ in $T$ → curves in $T$ differentiable at $0$ with velocity $v$ (resp. $iv$); reason: a curve with $g(t)=g+tv+O(t^2)$ is differentiable at 0; the Lean hypothesis is weaker, so the statement implies the source's
-- source:
--   arXiv:2609.40270v1, Lemma D.2, p. 25

import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma D.2** (orthogonality at a closest target), arXiv:2609.40270v1, p. 25.
`T` is a phase-invariant family of unit vectors, `g ∈ T` a closest target to `ψ` and
`ψ = √(1 − d²) g + d η` with `⟨g, η⟩ = 0`, `‖η‖ = 1`, `0 < d < 1` (D.10). If `⟨g, v⟩ = 0` and both
`v` and `i v` are velocities at `0` of curves in `T` through `g` (D.12), then `⟨v, η⟩ = 0` (D.13). -/
theorem lemma_D_2 {ι : Type*} (T : Set (Ell2 ι)) (hT_unit : ∀ g ∈ T, ‖g‖ = 1)
    (hT_phase : ∀ g ∈ T, ∀ θ : ℝ, Complex.exp (θ * Complex.I) • g ∈ T)
    (ψ g η : Ell2 ι) (d : ℝ) (hg : g ∈ T) (hclosest : ∀ g' ∈ T, ‖inner ℂ g' ψ‖ ≤ ‖inner ℂ g ψ‖)
    (hd0 : 0 < d) (hd1 : d < 1) (hgη : inner ℂ g η = 0) (hη : ‖η‖ = 1)
    (hψ : ψ = ((Real.sqrt (1 - d ^ 2) : ℝ) : ℂ) • g + ((d : ℝ) : ℂ) • η)
    (v : Ell2 ι) (hgv : inner ℂ g v = 0)
    (hv : ∃ γ : ℝ → Ell2 ι, (∀ t, γ t ∈ T) ∧ γ 0 = g ∧ HasDerivAt γ v 0)
    (hiv : ∃ γ : ℝ → Ell2 ι, (∀ t, γ t ∈ T) ∧ γ 0 = g ∧ HasDerivAt γ (Complex.I • v) 0) :
    inner ℂ v η = 0 := by sorry

end GaussFlowTest
