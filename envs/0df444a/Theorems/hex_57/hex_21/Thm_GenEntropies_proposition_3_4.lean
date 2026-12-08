-- Prove2me | Theorems.hex_57.hex_21.Thm_GenEntropies_proposition_3_4
-- name    : GenEntropies.proposition_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:38.427234+00:00
-- url     : https://prove2.me/theorems/572190f8-a833-57fc-813b-0f1076aea14d
-- title:
--   Proposition 3.4 (AEP): $\lim_n\frac1nD^\epsilon_H(\rho^{\otimes n}\|\sigma^{\otimes n})=D(\rho\|\sigma)$ for $0<\epsilon<1$
-- statement:
--   For a state $\rho$, $\sigma\succeq0$ and $0<\varepsilon<1$: $\lim_{n\to\infty}\frac1nD^\varepsilon_H(\rho^{\otimes n}\|\sigma^{\otimes n})=D(\rho\|\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)$, with $D(\rho\|\sigma)=+\infty$ when $\operatorname{supp}\rho\not\subseteq\operatorname{supp}\sigma$ (and then the limit is $+\infty$).
--
--   Differences from the source:
--   - reading: ρ and σ unstated → ρ a normalized state, σ ⪰ 0 not necessarily normalized; reason: the paper's setting for D(ρ‖σ) [41] and its use with σ = 1_A ⊗ ρ_B in Proposition 3.7; for Tr ρ < 1 the left side is eventually −∞
--   - encoding: D(ρ‖σ) = Tr[ρ(log ρ − log σ)] → relEnt: the same trace if supp ρ ⊆ supp σ, else +∞; reason: the standard convention for the Umegaki relative entropy; log 0 := 0 on kernels does not contribute on supp ρ ⊆ supp σ
--   - encoding: lim_{n→∞} (1/n)· → Tendsto in EReal of ((1/n : ℝ) : EReal) * D_H over n ∈ ℕ (n = 0 included, value irrelevant to the limit); reason: the limit may be +∞
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Proposition 3.4, p. 9

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Proposition 3.4 (Asymptotic equipartition property), arXiv:1211.3141v2, p. 9, Eq. (26). For
a state `ρ`, `σ ≥ 0` and `0 < ε < 1`: `lim_{n→∞} (1/n) D^ε_H(ρ^{⊗n}‖σ^{⊗n}) = D(ρ‖σ)`, the
relative entropy `Tr ρ(log ρ − log σ)` (`+∞` if `supp ρ ⊄ supp σ`). -/
theorem proposition_3_4 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ => (((1 : ℝ) / n : ℝ) : EReal) * DH ε (tensorPowOp ρ n) (tensorPowOp σ n))
      atTop (𝓝 (relEnt ρ σ)) := by sorry

end GenEntropies
