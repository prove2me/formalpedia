-- Prove2me | Theorems.hex_c4.hex_46.Thm_QCatCVQC_claim_6
-- name    : QCatCVQC.claim_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:45.509105+00:00
-- url     : https://prove2.me/theorems/c446af52-9f55-5818-bb54-3e1cb0e0dbe4
-- title:
--   Claim 6 — martingale tail (8)
-- statement:
--   Let $X_i=1$ iff the verifier picked $V_C$ in repetition $i$ and the prover passed it, with $X_i=0$ after an abort. For every $\gamma\in(0,1)$,
--
--   $$\Pr\Big[\sum_{i\in[N]}X_i-\sum_{i\in[N]}\mathbb E[X_i\mid\tau_{i-1}]\ge\gamma N\Big]\le\exp(-\gamma^2N/2).\qquad(8)$$
--
--   Differences from the source:
--   - generalization: the unconditioned experiment of Construction 4 with a QPT prover → every sequential test/check experiment with fair branch choices and arbitrary history-dependent conditional laws; reason: the proof uses only these features; Construction 4 with any prover induces such an experiment
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 52 (PDF 55), Claim 6, eq. (8)

import Mathlib
import Definitions.hex_8a.hex_8b.Def_QCatCVQC_Amp_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Claim 6** (proof of Theorem 14; arXiv:2602.09282v2, p. 52, PDF 55). Let `X_i = 1` iff the verifier
picked `V_C` in repetition `i` and the prover passed it (and `X_i = 0` after an abort). Then for every
`γ ∈ (0, 1)`, `Pr[Σ_i X_i − Σ_i E[X_i | τ_{i−1}] ≥ γN] ≤ exp(−γ²N/2)` (8). -/
theorem claim_6 {E : Type} [Fintype E] [Inhabited E] (g : RepGame E) (hg : g.Valid) (N : ℕ) (γ : ℝ) (hγ : 0 < γ ∧ γ < 1) :
    g.P N (fun h => γ * N ≤ ∑ i, Xi h i - ∑ i, g.condX h i) ≤ Real.exp (-(γ ^ 2 * N / 2)) := by sorry

end QCatCVQC
