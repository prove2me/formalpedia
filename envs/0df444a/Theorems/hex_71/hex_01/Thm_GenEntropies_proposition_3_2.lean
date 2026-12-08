-- Prove2me | Theorems.hex_71.hex_01.Thm_GenEntropies_proposition_3_2
-- name    : GenEntropies.proposition_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:37.573639+00:00
-- url     : https://prove2.me/theorems/71010759-b524-565f-8689-1566bb28208a
-- title:
--   Proposition 3.2: $D^\epsilon_H\le\log\frac{\epsilon}{\epsilon-\delta}$, $D^\epsilon_H\ge-\log(1-\min(1,\frac{1-\epsilon}{\epsilon})\delta)$ (corrected: lower bounds of (20) for small $\epsilon$)
-- statement:
--   For states $\rho,\sigma$, $0<\varepsilon<1$ and $\delta=D(\rho,\sigma)$: (i) if $\delta<\varepsilon$, $D^\varepsilon_H(\rho\|\sigma)\le\log\frac{\varepsilon}{\varepsilon-\delta}$; (ii) if $\varepsilon\ge\frac12$, $\log\frac{\varepsilon}{\varepsilon-(1-\varepsilon)\delta}\le D^\varepsilon_H(\rho\|\sigma)$ (read as $+\infty$ when the denominator is $0$); (iii) $-\log\big(1-\min(1,\frac{1-\varepsilon}\varepsilon)\delta\big)\le D^\varepsilon_H(\rho\|\sigma)$; (iv) $\min(1,\frac{1-\varepsilon}\varepsilon)\delta\le D^\varepsilon_H(\rho\|\sigma)$, and the Pinsker-like $\frac{1-\varepsilon}\varepsilon\delta\le D^\varepsilon_H(\rho\|\sigma)$ for $\varepsilon\ge\frac{\ln2}{1+\ln2}$; (v) $D^\varepsilon_H(\rho\|\sigma)=0$ if and only if $\rho=\sigma$.
--
--   Differences from the source:
--   - correction: log(ε/(ε − (1 − ε)δ)) ≤ D^ε_H(ρ‖σ) and ((1 − ε)/ε)·D(ρ, σ) ≤ D^ε_H(ρ‖σ) for every 0 < ε < 1 → the logarithmic bound for ε ≥ 1/2 and the Pinsker-like bound for ε ≥ ln 2/(1 + ln 2) ≈ 0.409, and for every ε the bounds −log(1 − min(1, (1 − ε)/ε)δ) ≤ D^ε_H and min(1, (1 − ε)/ε)δ ≤ D^ε_H, which coincide with the printed ones for ε ≥ 1/2; reason: false below these thresholds: ρ = |0⟩⟨0|, σ = 1/2 on ℂ² (δ = 1/2), ε = 2/5 give the optimal test diag(2/5, 0), D^ε_H = 1 < log 4 = 2; at ε = 1/10 the Pinsker form claims 4.5 ≤ 1; for every ε < 1/2 (resp. ε < ln 2/(1 + ln 2)) the classical pair ρ = |0⟩⟨0|, σ = diag(1 − δ, δ) with small δ > 0 has D^ε_H = −log(1 − δ), below the printed logarithmic (resp. Pinsker-like) bound, so the thresholds are exact; the Pinsker-like bound on [ln 2/(1 + ln 2), 1/2) follows from the corrected logarithmic bound since −log₂(1 − δ) ≥ δ/ln 2. The proof's test (22) has ε − µ < 0 when Tr({ρ > σ}ρ) > ε; the tests (ε/p){ρ > σ} and {ρ > σ} + ((ε − p)/(1 − p))(1 − {ρ > σ}), p = Tr({ρ > σ}ρ), give the corrected bound
--   - reading: log(ε/(ε − δ)) with no condition → the upper bound under δ < ε; reason: the printed expression is undefined for δ ≥ ε
--   - encoding: log(ε/(ε − (1 − ε)δ)) → −log₂(1 − (1 − ε)δ/ε) via negLog2 on [0, ∞], +∞ when the argument is 0; reason: the same number where defined; at ε = 1/2, δ = 1 (orthogonal states) both sides are +∞
--   - encoding: δ = D(ρ, σ), the trace distance → genTraceDist ρ σ; reason: for normalized states it equals ½‖ρ − σ‖₁
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Proposition 3.2, p. 8

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Proposition 3.2 (Relation to trace distance), arXiv:1211.3141v2, p. 8, Eq. (20) (corrected).
For states `ρ, σ`, `0 < ε < 1` and `δ = D(ρ, σ)`:
(i) `D^ε_H(ρ‖σ) ≤ log(ε/(ε − δ))` when `δ < ε`;
(ii) for `ε ≥ 1/2`, `log(ε/(ε − (1 − ε)δ)) ≤ D^ε_H(ρ‖σ)` (written `−log(1 − (1−ε)δ/ε)`, `+∞` at `0`);
(iii) `−log(1 − min(1, (1−ε)/ε) δ) ≤ D^ε_H(ρ‖σ)` for every `ε`;
(iv) `min(1, (1−ε)/ε) δ ≤ D^ε_H(ρ‖σ)`, and the Pinsker-like `((1−ε)/ε) δ ≤ D^ε_H(ρ‖σ)` for
`ε ≥ ln 2/(1 + ln 2)`;
(v) `D^ε_H(ρ‖σ) = 0 ↔ ρ = σ`. -/
theorem proposition_3_2 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : IsState σ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    (genTraceDist ρ σ < ε →
        DH ε ρ σ ≤ ((Real.logb 2 (ε / (ε - genTraceDist ρ σ)) : ℝ) : EReal)) ∧
      (1 / 2 ≤ ε →
        negLog2 (ENNReal.ofReal (1 - (1 - ε) * genTraceDist ρ σ / ε)) ≤ DH ε ρ σ) ∧
      negLog2 (ENNReal.ofReal (1 - min 1 ((1 - ε) / ε) * genTraceDist ρ σ)) ≤ DH ε ρ σ ∧
      ((min 1 ((1 - ε) / ε) * genTraceDist ρ σ : ℝ) : EReal) ≤ DH ε ρ σ ∧
      (Real.log 2 / (1 + Real.log 2) ≤ ε →
        (((1 - ε) / ε * genTraceDist ρ σ : ℝ) : EReal) ≤ DH ε ρ σ) ∧
      (DH ε ρ σ = 0 ↔ ρ = σ) := by sorry

end GenEntropies
