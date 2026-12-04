-- Prove2me | Theorems.hex_85.hex_c2.Thm_Formalism_FourierDecayAlt_P_PBH_rc_E
-- name    : Formalism.FourierDecayAlt.P.PBH.rc_E
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:04:59.916153+00:00
-- url     : https://prove2.me/theorems/85c26227-696d-5205-9a2c-e8d1ac4b7347
-- title:
--   PBH: rc E
-- statement:
--   The PBH construction uses the rc E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L339-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L339-L345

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

theorem Formalism.FourierDecayAlt.P.PBH.rc_E (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) (b : Fin j) :
    (U.Rn k 1 ρ y * Matrix.of x.1) (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) b =
      ct x b - uu x y b + (-(1 / 2 : ℂ) * nn y + Complex.I * (dy y : ℂ)) * cb x b := by sorry
