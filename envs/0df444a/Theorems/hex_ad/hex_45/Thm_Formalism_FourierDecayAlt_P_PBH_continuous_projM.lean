-- Prove2me | Theorems.hex_ad.hex_45.Thm_Formalism_FourierDecayAlt_P_PBH_continuous_projM
-- name    : Formalism.FourierDecayAlt.P.PBH.continuous_projM
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:57:59.698993+00:00
-- url     : https://prove2.me/theorems/ad45bd46-18dc-5fc2-8c11-1f00ccdbe17f
-- title:
--   PBH: continuous proj M
-- statement:
--   The PBH construction uses the continuous proj M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasurableEmbeddingLevM.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasurableEmbeddingLevM.lean#L27-L29

import Definitions.hex_ec.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousZetaL
import Definitions.hex_fd.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableEmbeddingLevM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.continuous_projM : Continuous (projM (k := k) (ρ := ρ)) := by sorry
