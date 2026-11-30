-- Prove2me | Theorems.hex_69.hex_d2.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_isotropicNormalFormFull_statement
-- name    : Formalism.FourierDecayAlt.P.SignAntidiagonal.isotropicNormalFormFull_statement
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:19:48.073969+00:00
-- url     : https://prove2.me/theorems/69d2cfed-1fb6-46eb-a458-ad88abd0c2c8
-- title:
--   Sign Antidiagonal: isotropic Normal Form Full statement
-- statement:
--   The Sign Antidiagonal construction uses the isotropic Normal Form Full statement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsotropicNormalFormFullStatement.lean#L11-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsotropicNormalFormFullStatement.lean#L11-L325

import Definitions.hex_33.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianPerturbedVectorOrthogonal
import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.QuantumDeterminants
noncomputable section

theorem Formalism.FourierDecayAlt.P.SignAntidiagonal.isotropicNormalFormFull_statement : IsotropicNormalFormFull := by sorry
