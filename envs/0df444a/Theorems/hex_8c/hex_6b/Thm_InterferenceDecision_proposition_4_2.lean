-- Prove2me | Theorems.hex_8c.hex_6b.Thm_InterferenceDecision_proposition_4_2
-- name    : InterferenceDecision.proposition_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:53.698005+00:00
-- url     : https://prove2.me/theorems/8c6b2855-d534-5b61-a288-9ec01f7c1680
-- title:
--   Proposition 4.2 — exchangeable A/A experiment: E[ĜTE_N|Z] = 0 and E[V̂ar_N|Z] = Var(ĜTE_N|Z) = (1/N₁ + 1/N₀)(V − C)
-- statement:
--   Consider an A/A experiment with exchangeable observations (Assumption 4.1), bounded, $0<a<1$. Then:
--   1. for every $\zeta$ with $N_0,N_1>0$, $E[\widehat{GTE}_N\mid Z=\zeta]=0$; in particular $E[\widehat{GTE}_N\mid N_0>0,N_1>0]=0$;
--   2. for every $\zeta$ with $N_0,N_1>0$, $Var(\widehat{GTE}_N\mid Z=\zeta)=(1/N_1+1/N_0)(V-C)$, and for every $\zeta$ with $N_0,N_1>1$, $E[\widehat{Var}_N\mid Z=\zeta]=(1/N_1+1/N_0)(V-C)$;
--   3. $E[\widehat{Var}_N\mid N_0>1,N_1>1]=Var(\widehat{GTE}_N\mid N_0>1,N_1>1)=E[1/N_1+1/N_0\mid N_0>1,N_1>1](V-C)$,
--
--   where $V=Var(Y_i)$ and $C=Cov(Y_i,Y_j)$ for any $i\ne j$.
--
--   Differences from the source:
--   - encoding: Y ∼ Q independent of Z, Z_i i.i.d. Bernoulli(a) (null (18)) → the joint law Q ⊗ Bernoulli(a)^{⊗N}: conditioning on an event A of Z is Σ_{ζ∈A} P(Z = ζ) ∫ ·(ζ, y) dQ(y) / P(Z ∈ A); reason: independence; same conditional expectations and laws
--   - reading: standing assumption of Section 4.1: sup_i |Y_i| ≤ M → BoundedObs Q: ∃ M, |Y_i| ≤ M for all i, Q-almost surely; reason: as stated on p. 19; Q is a probability measure on ℝ^N
--   - reading: "For all Z with N0 > 0 and N1 > 0 … Further: E[V̂ar_N|Z] = Var(ĜTE_N|Z) = (1/N1 + 1/N0)(V − C)" → Var(ĜTE_N | Z = ζ) identity for N_0, N_1 > 0; E[V̂ar_N | Z = ζ] identity for N_0, N_1 > 1; reason: V̂ar_N is defined only for N_0, N_1 > 1 (p. 20); the variance identity holds for N_0, N_1 > 0 (proof, p. 60)
--   - encoding: V = Var(Y_i), C = Cov(Y_i, Y_j) for i ≠ j → stated for every pair i ≠ j (obsVar Q i, obsCov Q i j); reason: under exchangeability these do not depend on i, j
--   - encoding: conditioning events {N_1 > 0, N_0 > 0}, {N_1 > 1, N_0 > 1} → for N < 2 (resp. N < 4) the event is empty and both sides are 0/0 = 0; reason: excludes nothing: the identities are meant for N for which the events are possible
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Proposition 4.2, p. 21

import Mathlib
import Definitions.hex_0f.hex_2e.Def_InterferenceDecision_AAGeneral

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Proposition 4.2** (arXiv:2410.06580v4, Proposition 4.2, p. 21). Consider an A/A experiment
with exchangeable observations (Assumption 4.1). For all `Z` with `N₀ > 0` and `N₁ > 0`,
`E[ĜTE_N | Z] = 0`; in particular `E[ĜTE_N | N₀ > 0, N₁ > 0] = 0`. Further
`E[V̂ar_N | Z] = Var(ĜTE_N | Z) = (1/N₁ + 1/N₀)(V − C)` (the `Var` identity for `N₀, N₁ > 0`, the
`V̂ar_N` identity for `N₀, N₁ > 1`, where `V̂ar_N` is defined); in particular
`E[V̂ar_N | N₀ > 1, N₁ > 1] = Var(ĜTE_N | N₀ > 1, N₁ > 1) = E[1/N₁ + 1/N₀ | N₀ > 1, N₁ > 1](V − C)`.
Here `V = Var(Y_i)` and `C = Cov(Y_i, Y_j)` for any `i ≠ j`; conditioning on `Z = ζ` is integration
against `Q` (independence of `Y` and `Z`). -/
theorem proposition_4_2 {N : ℕ} (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q]
    (hQ : BoundedObs Q) (hex : Exchangeable Q) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ ζ : Fin N → Bool, BothArms ζ → ∫ y, gteHat ζ y ∂Q = 0) ∧
    aaCondExp Q a BothArms (fun ζ y => gteHat ζ y) = 0 ∧
    ∀ i j : Fin N, i ≠ j →
      (∀ ζ : Fin N → Bool, BothArms ζ →
        ∫ y, (gteHat ζ y - ∫ y', gteHat ζ y' ∂Q) ^ 2 ∂Q =
          (1 / (nTreat ζ : ℝ) + 1 / (nCtrl ζ : ℝ)) * (obsVar Q i - obsCov Q i j)) ∧
      (∀ ζ : Fin N → Bool, BothArms2 ζ →
        ∫ y, varHat ζ y ∂Q =
          (1 / (nTreat ζ : ℝ) + 1 / (nCtrl ζ : ℝ)) * (obsVar Q i - obsCov Q i j)) ∧
      aaCondExp Q a BothArms2 (fun ζ y => varHat ζ y) =
        aaCondVar Q a BothArms2 (fun ζ y => gteHat ζ y) ∧
      aaCondVar Q a BothArms2 (fun ζ y => gteHat ζ y) =
        aaCondExp Q a BothArms2 (fun ζ _ => 1 / (nTreat ζ : ℝ) + 1 / (nCtrl ζ : ℝ)) *
          (obsVar Q i - obsCov Q i j) := by sorry

end InterferenceDecision
