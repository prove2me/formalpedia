-- Prove2me | Theorems.hex_ae.hex_af.Thm_QAlgorithms_Papers_Independent_Intake100_P53_squeezing_parameter_realization
-- name    : QAlgorithms.Papers.Independent.Intake100.P53.squeezing_parameter_realization
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:49:25.18395+00:00
-- url     : https://prove2.me/theorems/aeaf3014-5661-59ab-a5a0-58f002d12369
-- title:
--   Finite-squeezing parameter realization for excess noise
-- statement:
--   Let $\eta\in(0,1)$ and let $\delta\ge 0$. Then there is $r_0\ge 0$ with
--   $$\delta = 2(1-\eta)\sinh^2 r_0.$$
--   Indeed $r_0=\operatorname{arsinh}\sqrt{\delta/(2(1-\eta))}$ works. This is the elementary
--   finite-squeezing parameter realization used in the Gaussian-noise realization of the
--   entangling cloner (Heid--Luetkenhaus, arXiv:quant-ph/0608015v4, section VII, (27)--(28)).
-- source:
--   Heid--Luetkenhaus, arXiv:quant-ph/0608015v4, section VII, eqs. (27)--(28), p. 6 (finite-squeezing realization of Gaussian noise); first conjunct of the Prove2Me milestone QAlgorithms.Papers.Independent.Intake100.P53.entangling_cloner.

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

theorem squeezing_parameter_realization (eta : ℝ) (he : 0 < eta) (he1 : eta < 1) :
    ∀ delta : ℝ, 0 ≤ delta → ∃ r0 : ℝ, 0 ≤ r0 ∧
      delta = 2 * (1 - eta) * Real.sinh r0 ^ 2 := by
  sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end
