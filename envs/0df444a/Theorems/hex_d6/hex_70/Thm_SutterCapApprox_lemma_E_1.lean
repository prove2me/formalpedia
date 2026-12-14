-- Prove2me | Theorems.hex_d6.hex_70.Thm_SutterCapApprox_lemma_E_1
-- name    : SutterCapApprox.lemma_E_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:22.917255+00:00
-- url     : https://prove2.me/theorems/d6704285-c4fa-5888-bf05-2f438e1f2c18
-- title:
--   Lemma E.1: $\nu(\log\nu^{-1}+\alpha)\le\varepsilon$ for $\nu\le\varepsilon/(\beta(\alpha+\log(\beta\varepsilon^{-1})))$
-- statement:
--   For $\alpha\in\mathbb R_{\ge0}$ consider $\iota(\nu):=\nu(\log\nu^{-1}+\alpha)$, $\nu>0$, and put $\beta=1+\frac{\log e}e$. For all $\varepsilon\in(0,2^\alpha\beta)$, if $\nu\le\dfrac{\varepsilon}{\beta(\alpha+\log(\beta\varepsilon^{-1}))}$, then $\iota(\nu)\le\varepsilon$ (logarithms base 2).
--
--   Differences from the source: none.
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Lemma E.1, p. 29

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
open Matrix MeasureTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Lemma E.1, arXiv:1407.8202v1, p. 29. For `α ∈ ℝ_{≥0}` consider `ι(ν) := ν (log ν⁻¹ + α)`,
`ν > 0`. For all `ε ∈ (0, 2^α (1 + log e/e))`, if
`ν ≤ ε / ((1 + log e/e)(α + log((1 + log e/e) ε⁻¹)))`, then `ι(ν) ≤ ε`. -/
theorem lemma_E_1 (α : ℝ) (hα : 0 ≤ α) :
    let β : ℝ := 1 + Real.logb 2 (Real.exp 1) / Real.exp 1
    ∀ ε : ℝ, 0 < ε → ε < (2 : ℝ) ^ α * β → ∀ ν : ℝ, 0 < ν →
      ν ≤ ε / (β * (α + Real.logb 2 (β * ε⁻¹))) → ν * (Real.logb 2 ν⁻¹ + α) ≤ ε := by sorry

end SutterCapApprox
