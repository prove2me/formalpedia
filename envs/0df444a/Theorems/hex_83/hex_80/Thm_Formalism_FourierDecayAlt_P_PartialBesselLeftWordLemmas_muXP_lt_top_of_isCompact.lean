-- Prove2me | Theorems.hex_83.hex_80.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_muXP_lt_top_of_isCompact
-- name    : Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.muXP_lt_top_of_isCompact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:26:07.568196+00:00
-- url     : https://prove2.me/theorems/83809d9e-1968-5091-a379-49c08a2719c1
-- title:
--   Partial Bessel Left Word Lemmas: mu XP lt top of is Compact
-- statement:
--   The Partial Bessel Left Word Lemmas construction uses the mu XP lt top of is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L277-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L277-L292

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
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.muXP_lt_top_of_isCompact (Bj : B.RealPlaceData k ρ Wp Wq) {K : Set (PBQ.XP k p ρ)} (hK : IsCompact K) :
    PBQ.muXP Bj K < ⊤ := by sorry
