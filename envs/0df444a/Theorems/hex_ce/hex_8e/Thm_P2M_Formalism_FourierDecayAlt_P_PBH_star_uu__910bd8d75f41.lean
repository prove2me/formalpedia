-- Prove2me | Theorems.hex_ce.hex_8e.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_star_uu__910bd8d75f41
-- name    : P2M_Formalism_FourierDecayAlt_P_PBH_star_uu__910bd8d75f41
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:52:12.453081+00:00
-- url     : https://prove2.me/theorems/ce8efbaa-c43c-514b-8209-0a88791fa730
-- title:
--   P2 M Formalism Fourier Decay Alt P PBH star uu  910bd8d75f41: P2 M Formalism Fourier Decay Alt P PBH star uu  910bd8d75f41
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBH star uu  910bd8d75f41 construction uses the P2 M Formalism Fourier Decay Alt P PBH star uu  910bd8d75f41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L147-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L147-L154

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

theorem P2M_Formalism_FourierDecayAlt_P_PBH_star_uu__910bd8d75f41 (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) (a : Fin j) : star (uu' x y a) = uu x y a := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBH».«star_uu'» := P2M_Formalism_FourierDecayAlt_P_PBH_star_uu__910bd8d75f41
