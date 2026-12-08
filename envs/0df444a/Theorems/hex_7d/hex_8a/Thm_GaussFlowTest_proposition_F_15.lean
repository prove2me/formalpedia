-- Prove2me | Theorems.hex_7d.hex_8a.Thm_GaussFlowTest_proposition_F_15
-- name    : GaussFlowTest.proposition_F_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:45:29.214175+00:00
-- url     : https://prove2.me/theorems/7d8acfad-1d15-5681-8ad8-ddba898baba7
-- title:
--   Proposition F.15 — $R_{\mathrm{diff},4}\ge\max\{\ell_B,h_{4,3/2}\}(d_G^2)$; smallest $t^2$ coefficient $3/2$; $|0\rangle,|3\rangle$ asymptotics
-- statement:
--   For every $n$ and unit $\psi\in F_n$: $R_{\mathrm{diff},4}(\psi)\ge\max\{\ell_B(d_G^2),h_{4,3/2}(d_G^2)\}$ (F.115). The coefficient $\|(I-P_{\mathrm{diff},4})D(g^{\otimes4})[\eta]\|^2$ of $t^2$ in (D.21) is at least $3/2$ for every closest full Gaussian $g$ and normalized deviation $\eta$ as in (D.10), and the value $3/2$ is attained (for every $n\ge1$). For the one-mode states $\psi_t=\sqrt{1-t^2}|0\rangle+t|3\rangle$: $R_{\mathrm{diff},4}(\psi_t)=\frac32t^2+o(t^2)$ and $R_{G,3}(\psi_t)=\frac23t^2+o(t^2)$ as $t\to0$ (F.116a).
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
--   - encoding: Haar averages of copy rotations $\Gamma(I_n\otimes O)$ → the projectors onto the vectors unchanged by the rotations, written through Bargmann functions ($F(z)\mapsto F(zO)$); reason: the Haar average of a unitary representation is the projector onto its fixed vectors ((C.10), (F.11)-(F.12)); Bargmann functions determine vectors
--   - reading: 'the smallest coefficient of $t^2$ … over all normalized deviations from a closest full Gaussian is $3/2$' → a lower bound $3/2$ for every $n$ and every closest-target expansion, and attainment for every $n\ge1$; reason: the minimum over all deviations; the example $|0\rangle,|3\rangle$ with vacuum modes attains it
-- source:
--   arXiv:2609.40270v1, Proposition F.15, p. 83

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Proposition F.15** (four-copy difference-output bound), arXiv:2609.40270v1, p. 83.
Every unit input has `R_{diff,4}(ψ) ≥ max{ℓ_B(d_G²), h_{4,3/2}(d_G²)}` (F.115). The smallest
coefficient of `t²` in (D.21), `‖(I − P_{diff,4}) D(g^{⊗4})[η]‖²`, over all normalized deviations `η`
from a closest full Gaussian `g` (D.10), is `3/2`, attained on every number `n ≥ 1` of modes. For the one-mode states
`ψ_t = √(1 − t²)|0⟩ + t|3⟩`: `R_{diff,4}(ψ_t) = (3/2)t² + o(t²)` and `R_{G,3}(ψ_t) = (2/3)t² + o(t²)`
as `t → 0` (F.116a). -/
theorem proposition_F_15 :
    (∀ (n : ℕ) (ψ : Ell2 (Fin n → ℕ)), ‖ψ‖ = 1 →
      max (ellB (distTo ψ (Gb n) ^ 2)) (hql 4 (3 / 2) (distTo ψ (Gb n) ^ 2)) ≤ Rdiff4 ψ) ∧
    (∀ (n : ℕ) (ψ g η : Ell2 (Fin n → ℕ)) (d : ℝ), IsClosestExpansion (Gb n) ψ g η d →
      3 / 2 ≤ rejNorm (testDiff4 n) (dTensor 4 g η)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ (ψ g η : Ell2 (Fin n → ℕ)) (d : ℝ), IsClosestExpansion (Gb n) ψ g η d ∧
      rejNorm (testDiff4 n) (dTensor 4 g η) = 3 / 2) ∧
    (fun t : ℝ => Rdiff4 (twoState t (bket (fun _ : Fin 1 => 0)) (bket (fun _ : Fin 1 => 3))) -
        3 / 2 * t ^ 2) =o[nhds 0] (fun t : ℝ => t ^ 2) ∧
    (fun t : ℝ => rejProb (testGq 1 3) (twoState t (bket (fun _ : Fin 1 => 0)) (bket (fun _ : Fin 1 => 3))) -
        2 / 3 * t ^ 2) =o[nhds 0] (fun t : ℝ => t ^ 2) := by sorry

end GaussFlowTest
