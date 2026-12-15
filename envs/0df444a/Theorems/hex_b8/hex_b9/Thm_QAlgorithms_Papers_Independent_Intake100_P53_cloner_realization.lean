-- Prove2me | Theorems.hex_b8.hex_b9.Thm_QAlgorithms_Papers_Independent_Intake100_P53_cloner_realization
-- name    : QAlgorithms.Papers.Independent.Intake100.P53.cloner_realization
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:50:40.711874+00:00
-- url     : https://prove2.me/theorems/b8b98ddb-5f12-56ba-bcf0-8d6518e4a214
-- title:
--   Finite-squeezing entangling-cloner vector and reduced thermal channel
-- statement:
--   Let $\kappa>0$, $\eta\in(0,1)$, $r\ge0$, $\gamma\in\mathbb{R}$, and let
--   $P=(\kappa,\eta,2(1-\eta)\sinh^2 r)$ be the corresponding coherent-heterodyne parameter
--   tuple. The number-basis cloner vector `clonerVector eta r gamma alpha` is realized
--   coordinatewise by `clonerCoefficient`, has norm $1$, and its two-mode reduced matrix
--   elements (as absolutely summable series) equal the matrix elements of
--   `receivedState P alpha` in the Fock basis. This is exactly the second conjunct of the
--   mission milestone `entangling_cloner` (Heid--Luetkenhaus, section VII, (27)--(28)).
-- source:
--   Heid--Luetkenhaus, arXiv:quant-ph/0608015v4, section VII, eqs. (27)--(28), p. 6 (coefficients and reduced thermal channel of the constructed finite-squeezing cloner); second conjunct of the Prove2Me milestone QAlgorithms.Papers.Independent.Intake100.P53.entangling_cloner.

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

theorem cloner_realization (kappa eta r gamma : ℝ) (hk : 0 < kappa)
    (he : 0 < eta) (he1 : eta < 1) (hr : 0 ≤ r) :
    let P : CoherentHeterodyneParameters := ⟨kappa, eta, 2 * (1 - eta) * Real.sinh r ^ 2,
      hk, he, he1.le, mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr he1.le)) (sq_nonneg _)⟩
    ∀ alpha : ℂ,
      (∀ z, clonerVector eta r gamma alpha z = clonerCoefficient eta r gamma alpha z) ∧
      ‖clonerVector eta r gamma alpha‖ = 1 ∧
      ∀ m n : ℕ,
        Summable (fun z : ℕ × ℕ => clonerVector eta r gamma alpha (m, z) *
          conj (clonerVector eta r gamma alpha (n, z))) ∧
        (∑' z : ℕ × ℕ, clonerVector eta r gamma alpha (m, z) *
          conj (clonerVector eta r gamma alpha (n, z))) =
          receivedState P alpha (fockKet n) m := by
  sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end
