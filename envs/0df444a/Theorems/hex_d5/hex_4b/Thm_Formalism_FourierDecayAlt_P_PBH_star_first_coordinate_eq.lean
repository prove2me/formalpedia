-- Prove2me | Theorems.hex_d5.hex_4b.Thm_Formalism_FourierDecayAlt_P_PBH_star_first_coordinate_eq
-- name    : Formalism.FourierDecayAlt.P.PBH.star_first_coordinate_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:05:43.773484+00:00
-- url     : https://prove2.me/theorems/d54badcd-c556-5dbf-ac6d-c24e89848812
-- title:
--   PBH: star first coordinate eq
-- statement:
--   The PBH construction uses the star first coordinate eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L384-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L384-L392

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
open Dx2.Split

theorem Formalism.FourierDecayAlt.P.PBH.star_first_coordinate_eq (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) (a : Fin j) :
    star (r0 x y a) = star (ct x a) - (1 / 2 : ℂ) * uu' x y a - Complex.I * (dy y : ℂ) * star (cb x a) := by sorry
