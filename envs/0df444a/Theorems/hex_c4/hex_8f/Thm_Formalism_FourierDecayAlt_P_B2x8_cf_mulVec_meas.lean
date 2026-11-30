-- Prove2me | Theorems.hex_c4.hex_8f.Thm_Formalism_FourierDecayAlt_P_B2x8_cf_mulVec_meas
-- name    : Formalism.FourierDecayAlt.P.B2x8.cf_mulVec_meas
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T14:59:33.697018+00:00
-- url     : https://prove2.me/theorems/c48ff48d-5f33-4189-bc7a-c03b1164c528
-- title:
--   B2x8: cf mul Vec meas
-- statement:
--   The B2x8 construction uses the cf mul Vec meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L1282-L1282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L1282-L1282

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B2x8
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r' : ℕ}

theorem Formalism.FourierDecayAlt.P.B2x8.cf_mulVec_meas (g : Mat k (1 + r')) : Measurable fun x : Fin (2 * (1 + r') + k + 1) → ℂ => g *ᵥ x := by sorry
