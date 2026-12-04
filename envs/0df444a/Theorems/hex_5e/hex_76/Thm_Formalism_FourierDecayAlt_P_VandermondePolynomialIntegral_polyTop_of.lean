-- Prove2me | Theorems.hex_5e.hex_76.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_polyTop_of
-- name    : Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.polyTop_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:31:19.110082+00:00
-- url     : https://prove2.me/theorems/5e765ddf-badf-5d16-9eda-3dbc7a5b12a1
-- title:
--   Vandermonde Polynomial Integral: poly Top of
-- statement:
--   The Vandermonde Polynomial Integral construction uses the poly Top of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PolyTopOf.lean#L24-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PolyTopOf.lean#L24-L74

import Definitions.hex_03.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothOnHOfLoc
import Definitions.hex_fe.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolyTopOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.polyTop_of (hKA : KrAA) : PBN.PolyTop := by sorry
