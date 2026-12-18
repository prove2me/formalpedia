-- Prove2me | Theorems.hex_9f.hex_14.Thm_OptLindbladSim_proposition_2_2
-- name    : OptLindbladSim.proposition_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:53.314891+00:00
-- url     : https://prove2.me/theorems/9f14c27d-82ac-5ba4-8279-5483f2d580d4
-- title:
--   Proposition 2.2 — discretization error: ‖Φ_δ − e^{δL}‖_⋄ ≤ 10(αδ)² and ‖Φ_δ^J − e^{tL}‖_⋄ ≤ 10τ²/J when αδ ≤ 1/2
-- statement:
--   Let $H$ be Hermitian, $\alpha_H,\alpha_B>0$, $\|H\|\le\alpha_H$, $\|B\|\le\alpha_B$ and $\alpha=\alpha_H+\alpha_B^2$. For every $\delta\ge0$ with $\alpha\delta\le1/2$, $\|\Phi_\delta-e^{\delta\mathcal L}\|_\diamond\le10(\alpha\delta)^2$; and for every $t\ge0$ and integer $J\ge1$ with $\delta=t/J$ and $\alpha\delta\le1/2$, $\|\Phi_\delta^J-e^{t\mathcal L}\|_\diamond\le10\tau^2/J$, $\tau=\alpha t$ (27).
--
--   Differences from the source:
--   - generalization: H_S = (ℂ²)^{⊗s} → an arbitrary finite index type ι; reason: the statement is about operators on H_S; s qubits is the instance ι = Bits s
--   - generalization: oracles satisfying (4)-(5) → only their consequences ‖H‖ ≤ α_H and ‖B‖ ≤ α_B (spectral norms), with H Hermitian; reason: (4)-(5) imply these bounds (p. 4); the proof (pp. 12-14) uses only them; the brief lists this as the allowed reading
--   - encoding: ‖·‖_⋄ (diamond norm) → the published RandomDimReduction.Channel.diamond, an [0,∞]-valued supremum over a reference of the input dimension, compared with ENNReal.ofReal of the bound; reason: for linear maps it equals the usual (unhalved) diamond norm; no junk value
--   - encoding: e^{δL}, e^{tL} → the published evolution H L δ (matrix exponential of δ·generator on matrix units, applied to X); reason: this is the exponential of the superoperator L
--   - encoding: δ = t/J in the second clause → t ≥ 0, J ≥ 1 an integer, δ := t/J, the J-fold iterate of Φ_δ; reason: the paper's discretization (p. 14)
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Proposition 2.2, p. 12

import Definitions.hex_7c.hex_d1.Def_OptLindbladSim_RationalStep

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Proposition 2.2 (Discretization error), arXiv:2609.18757v2, p. 12: if `‖H‖ ≤ α_H`,
`‖B‖ ≤ α_B`, `α = α_H + α_B²` and `αδ ≤ 1/2`, then `‖Φ_δ − e^{δL}‖_⋄ ≤ 10(αδ)²`, and for
`δ = t/J`, `‖Φ_δ^J − e^{tL}‖_⋄ ≤ 10τ²/J` with `τ = αt` (27). -/
theorem proposition_2_2 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (H : Op ι)
    (L : Fin m → Op ι) (αH αB : ℝ) (hαH : 0 < αH) (hαB : 0 < αB) (hH : H.IsHermitian)
    (hHn : spectral H ≤ αH) (hBn : spectral (stackB L) ≤ αB) :
    (∀ δ : ℝ, 0 ≤ δ → alphaTot αH αB * δ ≤ 1 / 2 →
      RandomDimReduction.Channel.diamond (fun X => Phi δ H L X - evolution H L δ X) ≤
        ENNReal.ofReal (10 * (alphaTot αH αB * δ) ^ 2)) ∧
    (∀ (t : ℝ) (J : ℕ), 0 ≤ t → 1 ≤ J → alphaTot αH αB * (t / J) ≤ 1 / 2 →
      RandomDimReduction.Channel.diamond
          (fun X => (Phi (t / J) H L)^[J] X - evolution H L t X) ≤
        ENNReal.ofReal (10 * (alphaTot αH αB * t) ^ 2 / J)) := by sorry

end OptLindbladSim
