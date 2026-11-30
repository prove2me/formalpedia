-- Prove2me | Theorems.hex_85.hex_df.Thm_Formalism_FourierDecayAlt_P5_coordinate_extension_measurable
-- name    : Formalism.FourierDecayAlt.P5.coordinate_extension_measurable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T16:39:43.965742+00:00
-- url     : https://prove2.me/theorems/85df769b-6d82-4640-9497-315faadfc052
-- title:
--   P5: coordinate extension measurable
-- statement:
--   The P5 construction uses the coordinate extension measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelIntegrandAestronglyMeasurable.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelIntegrandAestronglyMeasurable.lean#L86-L90

import Definitions.hex_5d.hex_b1.Def_Formalism_HermitianCurvature_CompositeFormulaOfDensities
import Definitions.hex_92.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsInnerAddSmulRight
import Definitions.hex_a3.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelIntegrandAestronglyMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
variable {r : ℕ}

theorem Formalism.FourierDecayAlt.P5.coordinate_extension_measurable (i : Fin (r + 1)) (c : Fin r → ℂ) : Measurable (coordinateExtension i c) := by sorry
