-- Prove2me | Theorems.hex_c2.hex_42.Thm_QCatCVQC_claim_5
-- name    : QCatCVQC.claim_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:40.241037+00:00
-- url     : https://prove2.me/theorems/c2428200-e359-52fc-8d0a-a0ab965c8dec
-- title:
--   Claim 5 — accepted but not Good is exponentially unlikely
-- statement:
--   In the unconditioned repetition experiment,
--
--   $$\Pr[\tau_\lambda\text{ is accepted and }\tau_\lambda\notin\mathsf{Good}_\lambda]\le e^{-\eta\Delta N/48},$$
--
--   $\Delta=c-s$, $\mathsf{Good}$ as in Definition 14 with $K=\lfloor\Delta N/24\rfloor$.
--
--   Differences from the source:
--   - generalization: the unconditioned experiment of Construction 4 with a QPT prover → every sequential test/check experiment with fair branch choices and arbitrary history-dependent conditional laws; reason: the proof uses only these features; Construction 4 with any prover induces such an experiment
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 52 (PDF 55), Claim 5

import Mathlib
import Definitions.hex_8a.hex_8b.Def_QCatCVQC_Amp_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Claim 5** (proof of Theorem 14; arXiv:2602.09282v2, p. 52, PDF 55). The unconditioned experiment
of Construction 4 satisfies `Pr[τ_λ is accepted and τ_λ ∉ Good_λ] ≤ e^{−ηΔN/48}`, `Δ = c − s`.

Stated for every sequential test/check experiment: fair branch choices, arbitrary history-dependent
conditional laws of the verdicts (Definition 14 with `K = ⌊ΔN/24⌋`). -/
theorem claim_5 {E : Type} [Fintype E] [Inhabited E] (g : RepGame E) (hg : g.Valid) (N : ℕ) (c s η : ℝ) (hη : 0 < η ∧ η ≤ 1) (hΔ : 0 < c - s) :
    g.P N (fun h => acceptedH c s h ∧ ¬ g.Good c s η h) ≤ Real.exp (-(η * (c - s) * N / 48)) := by sorry

end QCatCVQC
