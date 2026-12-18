-- Prove2me | Theorems.hex_d8.hex_5e.Thm_QNonlinSingle_lemma_S6
-- name    : QNonlinSingle.lemma_S6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:59.277879+00:00
-- url     : https://prove2.me/theorems/d85e7b28-2f3f-574e-839e-4d1d702d154e
-- title:
--   Lemma S6 — permutation traces with O are bounded by g(O) and √g(O)
-- statement:
--   For $k\ge1$, a state $\rho$ and an observable $O$ with $O\succeq0$ or $\operatorname{tr}O=0$: $|\operatorname{tr}[(\rho^{\otimes k}\otimes O^{\otimes2})R_\pi]|\le g(O)$ for every $\pi\in S_{k+2}$, and $|\xi^O_k|\le\max_{\pi\in S_{k+1}}|\operatorname{tr}[(\rho^{\otimes k}\otimes O)R_\pi]|\le\sqrt{g(O)}$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - encoding: |ξ^O_k| ≤ max_π |tr[(ρ^{⊗k} ⊗ O)R_π]| ≤ √g(O) → ∃ π with |ξ^O_k| ≤ |tr[(ρ^{⊗k} ⊗ O)R_π]|, and ∀ π |tr[(ρ^{⊗k} ⊗ O)R_π]| ≤ √g(O); reason: the maximum over the finite group is attained; same statement
-- source:
--   arXiv:2605.09958v2, Lemma S6, SM p. 10 (PDF 20)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S6, SM p. 10 (PDF 20): for `k ≥ 1`, a state `ρ` and an observable
`O` with `O ≥ 0` or `tr(O) = 0`: `max_{π ∈ S_{k+2}} |tr[(ρ^{⊗k} ⊗ O^{⊗2})R_π]| ≤ g(O)` and
`|ξ^O_k| ≤ max_{π ∈ S_{k+1}} |tr[(ρ^{⊗k} ⊗ O)R_π]| ≤ √g(O)`. -/
theorem lemma_S6 (n k : ℕ) (hk : 1 ≤ k) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : IsDensity ρ)
    (hO : O.IsHermitian) (hO' : O.PosSemidef ∨ O.trace = 0) :
    (∀ π : Equiv.Perm (Fin (k + 2)), ‖permTrace (rhoThenObs2 (k := k) ρ O) π‖ ≤ gFun O) ∧
      (∃ π : Equiv.Perm (Fin (k + 1)), |xi ρ O k| ≤ ‖permTrace (rhoThenObs (k := k) ρ O) π‖) ∧
      (∀ π : Equiv.Perm (Fin (k + 1)),
        ‖permTrace (rhoThenObs (k := k) ρ O) π‖ ≤ Real.sqrt (gFun O)) := by sorry

end QNonlinSingle
