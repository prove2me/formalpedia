-- Prove2me | Theorems.hex_7f.hex_24.Thm_QNonlinSingle_lemma_S22
-- name    : QNonlinSingle.lemma_S22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:33.058249+00:00
-- url     : https://prove2.me/theorems/7f24586d-6620-58c0-b3ae-1570cce129e1
-- title:
--   Lemma S22 — concentration of tr(σ_b^t) under the weighted ensemble
-- statement:
--   For $b\in\{0,1\}$, integers $d\ge t\ge2$ and $N\ge0$, and $0<\eta\le1/2$: under the weighted law $\widetilde{\Pr}_{b,N}$ of the Gaussian matrix $G$ (density $Z_b(G)^Ng(G)/C_{b,N}$), $\widetilde{\Pr}_{b,N}\{|\operatorname{tr}(\sigma_b^t)-p^{(b)}_t|>4t\eta\}\le\eta^{-2}\big((t+1)^2/d+2N^2/d^2\big)$.
--
--   Differences from the source:
--
--   - encoding: b ∈ {0, 1}; G a d×t standard complex Gaussian matrix → b : Fin 2; G : Fin d → Fin t → ℂ with the Lebesgue density π^{−dt}e^{−Σ|G_{ia}|²}; reason: same law
-- source:
--   arXiv:2605.09958v2, Lemma S22, SM p. 42 (PDF 52)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_d0.hex_ea.Def_QNonlinSingle_LowerBound
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S22, SM p. 42 (PDF 52): for `b ∈ {0,1}`, integers `d ≥ t ≥ 2`,
`N ≥ 0` and `0 < η ≤ 1/2`, under the weighted law `P̃r_{b,N}` of the Gaussian matrix `G`,
`P̃r_{b,N}{|tr(σ_b^t) − p^{(b)}_t| > 4tη} ≤ η^{−2}((t+1)²/d + 2N²/d²)`. -/
theorem lemma_S22 (b : Fin 2) (d t N : ℕ) (η : ℝ) (htd : t ≤ d) (ht : 2 ≤ t) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 2) :
    weightedLaw d t b N {G | 4 * t * η < |moment (hardSigma b G) t - templateMoment t b t|} ≤
      ENNReal.ofReal ((η ^ 2)⁻¹ * (((t : ℝ) + 1) ^ 2 / d + 2 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2)) := by sorry

end QNonlinSingle
