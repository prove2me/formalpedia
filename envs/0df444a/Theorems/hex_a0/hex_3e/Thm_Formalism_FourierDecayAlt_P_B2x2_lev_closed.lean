-- Prove2me | Theorems.hex_a0.hex_3e.Thm_Formalism_FourierDecayAlt_P_B2x2_lev_closed
-- name    : Formalism.FourierDecayAlt.P.B2x2.lev_closed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T15:56:29.760621+00:00
-- url     : https://prove2.me/theorems/a03e8127-e776-43e5-be5a-ea2caa5fd834
-- title:
--   B2x2: lev closed
-- statement:
--   The B2x2 construction uses the lev closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactGroupHaarExists.lean#L354-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactGroupHaarExists.lean#L354-L369

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.REAL
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B2x2

theorem Formalism.FourierDecayAlt.P.B2x2.lev_closed (k r' : ℕ) (U : Set (Mat k r')) (hU : IsClosed U) : IsClosed (ιLev k 1 r' '' U) := by sorry
