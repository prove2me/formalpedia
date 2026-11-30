-- Prove2me | Theorems.hex_c2.hex_ec.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OG_nn_smul
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG.nn_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:16:28.939443+00:00
-- url     : https://prove2.me/theorems/c2ec3e82-65b6-5f66-888a-76fc24d69dfc
-- title:
--   OG: nn smul
-- statement:
--   The OG construction uses the nn smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasurableCoordinateMap.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasurableCoordinateMap.lean#L94-L97

import Definitions.hex_f3.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingProdRearrange
import Definitions.hex_b3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasMUpper
import Definitions.hex_ae.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbJConvCpt
import Definitions.hex_56.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableCoordinateMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG.nn_smul {α : Type*} [MeasurableSpace α] (c : NNReal) (μ : Measure α) : c • μ = ((c : ENNReal) • μ) := by sorry
