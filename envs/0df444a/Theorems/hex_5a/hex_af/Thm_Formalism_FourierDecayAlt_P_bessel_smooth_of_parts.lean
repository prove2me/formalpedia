-- Prove2me | Theorems.hex_5a.hex_af.Thm_Formalism_FourierDecayAlt_P_bessel_smooth_of_parts
-- name    : Formalism.FourierDecayAlt.P.bessel_smooth_of_parts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T16:52:50.936025+00:00
-- url     : https://prove2.me/theorems/5aafb6d7-245a-4825-ae00-d861b9ca7baa
-- title:
--   P: bessel smooth of parts
-- statement:
--   The P construction uses the bessel smooth of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BigCellOpenDomain.lean#L63-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BigCellOpenDomain.lean#L63-L75

import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_f0.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordKeyIdentity
import Definitions.hex_6b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellOpenDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.bessel_smooth_of_parts : Formalism.FourierDecayAlt.JF.JqSmoothOfParts := by sorry
