-- Prove2me | Theorems.hex_52.hex_21.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_loc_iot
-- name    : Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.loc_iot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:27:44.110636+00:00
-- url     : https://prove2.me/theorems/5221aeb7-7a03-5044-808c-5c85c1b9fcef
-- title:
--   Partial Bessel Left Word Lemmas: loc iot
-- statement:
--   The Partial Bessel Left Word Lemmas construction uses the loc iot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L123-L127

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4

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
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.loc_iot {m : ℕ∞} {f : Mat k r → E} {g : Mat k r} (h : CapelliWordSumExpansion.Loc m f (iotL k r g)) :
    CapelliWordSumExpansion.Loc m (fun y => f (iotL k r y)) g := by sorry
