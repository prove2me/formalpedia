-- Prove2me | Theorems.hex_4c.hex_13.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_good_dzb
-- name    : Formalism.FourierDecayAlt.P.SliceIntegralLemmas.good_dzb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:17:31.826552+00:00
-- url     : https://prove2.me/theorems/4c13a9e4-3fff-5132-bdd4-c4b9b6794c98
-- title:
--   Slice Integral Lemmas: good dzb
-- statement:
--   The Slice Integral Lemmas construction uses the good dzb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GoodCongr.lean#L78-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GoodCongr.lean#L78-L88

import Definitions.hex_e2.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtInt
import Definitions.hex_02.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem Formalism.FourierDecayAlt.P.SliceIntegralLemmas.good_dzb {Φ : X → V1 E} (h : Good Φ) : Good (dzbF Φ) := by sorry
