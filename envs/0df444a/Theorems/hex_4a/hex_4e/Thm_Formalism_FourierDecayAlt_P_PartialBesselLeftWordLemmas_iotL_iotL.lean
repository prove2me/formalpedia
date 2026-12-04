-- Prove2me | Theorems.hex_4a.hex_4e.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_iotL_iotL
-- name    : Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.iotL_iotL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:28:22.429567+00:00
-- url     : https://prove2.me/theorems/4a4e9d7d-1bc6-50be-bc31-d5cc6ab6753e
-- title:
--   Partial Bessel Left Word Lemmas: iot L iot L
-- statement:
--   The Partial Bessel Left Word Lemmas construction uses the iot L iot L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L28-L32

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.iotL_iotL (g : Mat k r) : iotL k r (iotL k r g) = g := by sorry
