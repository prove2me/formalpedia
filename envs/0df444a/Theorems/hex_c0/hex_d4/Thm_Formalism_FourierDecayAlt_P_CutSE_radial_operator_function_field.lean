-- Prove2me | Theorems.hex_c0.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutSE_radial_operator_function_field
-- name    : Formalism.FourierDecayAlt.P.CutSE.radial_operator_function_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:57:22.299491+00:00
-- url     : https://prove2.me/theorems/c0d4a5ce-6248-583d-acad-b16a30b5c92e
-- title:
--   Cut SE: radial operator function field
-- statement:
--   The Cut SE construction uses the radial operator function field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDOpFF.lean#L31-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDOpFF.lean#L31-L55

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_b7.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable
import Definitions.hex_12.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAsm
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_51.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDOpFF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.FFS

theorem Formalism.FourierDecayAlt.P.CutSE.radial_operator_function_field : RDOpFF := by sorry
