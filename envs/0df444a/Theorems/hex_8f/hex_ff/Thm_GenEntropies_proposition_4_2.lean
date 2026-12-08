-- Prove2me | Theorems.hex_8f.hex_ff.Thm_GenEntropies_proposition_4_2
-- name    : GenEntropies.proposition_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:39.94367+00:00
-- url     : https://prove2.me/theorems/8fff2166-783f-596c-8825-528975907e35
-- title:
--   Proposition 4.2: $D_{\min}-2\log\frac1{\epsilon}\le D^{1-\epsilon}_H\le D^{\sqrt{2\epsilon}}_{\min}-\log\frac1{1-\epsilon}$ and $H_{\max}(A|B)_\rho+2\log\frac1{\epsilon}\ge H^{1-\epsilon}_H(A|B)_\rho$
-- statement:
--   Let $0<\varepsilon<1$. For every state $\rho\in\mathcal S(\mathcal H)$ and $\sigma\in\mathcal P(\mathcal H)$:
--   $$D_{\min}(\rho\|\sigma)-\log\tfrac1{\varepsilon^2}\le D^{1-\varepsilon}_H(\rho\|\sigma)\le D^{\sqrt{2\varepsilon}}_{\min}(\rho\|\sigma)-\log\tfrac1{1-\varepsilon}\quad(51)$$
--   and for every state $\rho_{AB}$: $H_{\max}(A|B)_\rho+\log\frac1{\varepsilon^2}\ge H^{1-\varepsilon}_H(A|B)_\rho$ (52), with $H_{\max}$ the non-smoothed (14).
--
--   Differences from the source:
--   - encoding: 0 < ε ≤ 1 → 0 < ε < 1; reason: at ε = 1 the superscript 1 − ε = 0 makes D^0_H undefined (Eq. (5) divides by ε) and log(1/(1 − ε)) is undefined; only the undefined case is excluded
--   - generalization: ρ and σ have intersecting support → no support hypothesis; reason: if ρσ = 0 then Dmin(ρ‖σ) = +∞, D^{1−ε}_H(ρ‖σ) = +∞ (the projector onto supp ρ is a feasible test with Tr Qσ = 0) and D^{√(2ε)}_min ≥ Dmin = +∞, so (51) holds in EReal; read either as ρσ ≠ 0 or as supp ρ ∩ supp σ ≠ {0}, the Lean statement specializes to the printed one; (52) needs no support hypothesis
--   - reading: Hmax(A|B)_ρ in (52) → Hmax ρ = HmaxSmooth 0 ρ, Eq. (14) at ε = 0; reason: "the non-smoothed versions … are given by setting ε = 0" (p. 7)
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Proposition 4.2, p. 12

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Proposition 4.2, arXiv:1211.3141v2, p. 12, Eqs. (51)-(52), on `0 < ε < 1` (at the printed `ε = 1`, `D^0_H` and `log(1/(1−ε))` are undefined). For
`0 < ε < 1`: for every state `ρ` and `σ ≥ 0` on `H`,
`Dmin(ρ‖σ) − log(1/ε²) ≤ D^{1−ε}_H(ρ‖σ) ≤ D^{√(2ε)}_min(ρ‖σ) − log(1/(1 − ε))`;
and for every state `ρ_AB`, `Hmax(A|B)_ρ + log(1/ε²) ≥ H^{1−ε}_H(A|B)_ρ`. -/
theorem proposition_4_2 {d a b : Type*} [Fintype d] [DecidableEq d] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    (∀ ρ σ : Matrix d d ℂ, IsState ρ → σ.PosSemidef →
        Dmin ρ σ - ((Real.logb 2 (1 / ε ^ 2) : ℝ) : EReal) ≤ DH (1 - ε) ρ σ ∧
          DH (1 - ε) ρ σ ≤
            DminSmooth (Real.sqrt (2 * ε)) ρ σ - ((Real.logb 2 (1 / (1 - ε)) : ℝ) : EReal)) ∧
      (∀ ρ : Matrix (a × b) (a × b) ℂ, IsState ρ →
        HH (1 - ε) ρ ≤ Hmax ρ + ((Real.logb 2 (1 / ε ^ 2) : ℝ) : EReal)) := by sorry

end GenEntropies
