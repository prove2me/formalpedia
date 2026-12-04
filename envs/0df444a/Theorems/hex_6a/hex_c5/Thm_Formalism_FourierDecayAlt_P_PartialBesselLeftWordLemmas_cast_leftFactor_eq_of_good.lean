-- Prove2me | Theorems.hex_6a.hex_c5.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_cast_leftFactor_eq_of_good
-- name    : Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.cast_leftFactor_eq_of_good
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:27:12.843966+00:00
-- url     : https://prove2.me/theorems/6ac50813-96ff-5c82-ae7a-42c311ed95c8
-- title:
--   Partial Bessel Left Word Lemmas: cast left Factor eq of good
-- statement:
--   The Partial Bessel Left Word Lemmas construction uses the cast left Factor eq of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L164-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L164-L167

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
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.cast_leftFactor_eq_of_good {Bj : B.RealPlaceData k ρ Wp Wq} {x : PBQ.XP k p ρ} (hx : PBQ.GoodP Bj x) (e : p + ρ = n) :
    D.castM e (PBQ.sP Bj x) = sxF e x := by sorry
