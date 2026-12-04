-- Prove2me | Theorems.hex_50.hex_d0.Thm_Formalism_FourierDecayAlt_P_partial_bessel_smooth_compact_support
-- name    : Formalism.FourierDecayAlt.P.partial_bessel_smooth_compact_support
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:36:18.718202+00:00
-- url     : https://prove2.me/theorems/50d04a54-3348-5c4e-94fa-8ac22095c6e9
-- title:
--   P: partial bessel smooth compact support
-- statement:
--   The P construction uses the partial bessel smooth compact support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L516-L529
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L516-L529

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas

theorem Formalism.FourierDecayAlt.P.partial_bessel_smooth_compact_support : PartialBesselProperness.PbLoc := by sorry
