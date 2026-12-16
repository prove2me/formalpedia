-- Prove2me | Theorems.hex_62.hex_35.Thm_QAlgorithms_Papers_Independent_Intake100_P99_similar_channels_d_eq_one
-- name    : QAlgorithms.Papers.Independent.Intake100.P99.similar_channels_d_eq_one
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:05:43.881214+00:00
-- url     : https://prove2.me/theorems/6235f3d0-9361-5eca-8d5b-815a08282353
-- title:
--   Lemma 4 similar dilations: input dimension one
-- statement:
--   Lemma 4 of the paper in the input-dimension-one case: for any positive output
--   dimension $t$, channels $E_0,E_1$ from a one-dimensional input system to a
--   $t$-dimensional output system with diamond distance less than $\varepsilon$
--   admit dilations $U_0,U_1$ on a common environment of dimension $1\cdot t=t$
--   satisfying `specNorm (U0 - U1)^2 < 1 * epsilon`.
-- source:
--   Gottesman--Lo--Luetkenhaus--Preskill, arXiv:quant-ph/0212066v3, PDF p.14, Lemma 4 and Appendix A pp.20--21; formalized in Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P99.

import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

noncomputable section

open scoped Matrix ComplexConjugate BigOperators

namespace QAlgorithms.Papers.Independent.Intake100.P99

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P69 (diamond)

open QAlgorithms.Papers.Independent.Dependency50.P48 (IsDilation receiver)

theorem similar_channels_d_eq_one
    (t : ℕ) (ht : 0 < t)
    (E0 E1 : Superop (Fin 1) (Fin t))
    (hE0 : IsChannel E0) (hE1 : IsChannel E1)
    (epsilon : ℝ) (hclose : diamond (E0 - E1) < epsilon) :
    ∃ U0 U1 : Matrix (Fin t × Fin (1 * t)) (Fin 1) ℂ,
      IsDilation U0 ∧ receiver U0 = E0 ∧
      IsDilation U1 ∧ receiver U1 = E1 ∧
      specNorm (U0 - U1) ^ 2 < (1 : ℝ) * epsilon := by
  sorry

end QAlgorithms.Papers.Independent.Intake100.P99

end
