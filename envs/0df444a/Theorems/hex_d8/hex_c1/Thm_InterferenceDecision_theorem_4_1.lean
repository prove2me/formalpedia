-- Prove2me | Theorems.hex_d8.hex_c1.Thm_InterferenceDecision_theorem_4_1
-- name    : InterferenceDecision.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:09.490499+00:00
-- url     : https://prove2.me/theorems/d8c18080-62d9-5cdb-a8e0-cb84de4620ea
-- title:
--   Theorem 4.1 — in any A/A experiment ĜTE_N is unbiased and the naive variance estimator V̂ar_N is unbiased for Var(ĜTE_N)
-- statement:
--   In an A/A experiment — $N$ observations $Y\sim Q$ with an arbitrary joint law and bounded values, assignments $Z_1,\dots,Z_N$ i.i.d. Bernoulli($a$), $0<a<1$, independent of $Y$ — there holds
--   $$E[\widehat{GTE}_N\mid N_1>0,N_0>0]=0\qquad\text{and}\qquad E[\widehat{Var}_N\mid N_1>1,N_0>1]=Var(\widehat{GTE}_N\mid N_1>1,N_0>1).\quad(19)$$
--
--   Differences from the source:
--   - encoding: Y ∼ Q independent of Z, Z_i i.i.d. Bernoulli(a) (null (18)) → the joint law Q ⊗ Bernoulli(a)^{⊗N}: conditioning on an event A of Z is Σ_{ζ∈A} P(Z = ζ) ∫ ·(ζ, y) dQ(y) / P(Z ∈ A); reason: independence; same conditional expectations and laws
--   - reading: standing assumption of Section 4.1: sup_i |Y_i| ≤ M → BoundedObs Q: ∃ M, |Y_i| ≤ M for all i, Q-almost surely; reason: as stated on p. 19; Q is a probability measure on ℝ^N
--   - encoding: conditioning events {N_1 > 0, N_0 > 0}, {N_1 > 1, N_0 > 1} → for N < 2 (resp. N < 4) the event is empty and both sides are 0/0 = 0; reason: excludes nothing: the identities are meant for N for which the events are possible
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Theorem 4.1, p. 20

import Mathlib
import Definitions.hex_0f.hex_2e.Def_InterferenceDecision_AAGeneral

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Theorem 4.1** (arXiv:2410.06580v4, Theorem 4.1, p. 20). In an A/A experiment (bounded
observations `Y ∼ Q` with arbitrary joint law, `Z_i` i.i.d. Bernoulli(`a`), `0 < a < 1`, independent of
`Y`): `E[ĜTE_N | N₁ > 0, N₀ > 0] = 0` and `E[V̂ar_N | N₁ > 1, N₀ > 1] = Var(ĜTE_N | N₁ > 1, N₀ > 1)`
(19). -/
theorem theorem_4_1 {N : ℕ} (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q] (hQ : BoundedObs Q)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    aaCondExp Q a BothArms (fun ζ y => gteHat ζ y) = 0 ∧
    aaCondExp Q a BothArms2 (fun ζ y => varHat ζ y) =
      aaCondVar Q a BothArms2 (fun ζ y => gteHat ζ y) := by sorry

end InterferenceDecision
