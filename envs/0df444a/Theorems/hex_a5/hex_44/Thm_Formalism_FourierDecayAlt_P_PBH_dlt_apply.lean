-- Prove2me | Theorems.hex_a5.hex_44.Thm_Formalism_FourierDecayAlt_P_PBH_dlt_apply
-- name    : Formalism.FourierDecayAlt.P.PBH.dlt_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:52:13.835056+00:00
-- url     : https://prove2.me/theorems/a5447e28-9a45-5cd1-9607-31be6e978ba7
-- title:
--   PBH: dlt apply
-- statement:
--   The PBH construction uses the dlt apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L216-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L216-L222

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

theorem Formalism.FourierDecayAlt.P.PBH.dlt_apply (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) (a b : Fin j) :
    dlt x y a b = (1 / 2 : ℂ) * (star (cb x a) * ct x b - star (ct x a) * cb x b) +
      (1 / 2 : ℂ) * (uu' x y a * cb x b - star (cb x a) * star (uu' x y b)) +
      Complex.I * (dy y : ℂ) * (star (cb x a) * cb x b) := by sorry
