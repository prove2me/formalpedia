-- Prove2me | Theorems.hex_60.hex_36.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_qU_coe
-- name    : Formalism.FourierDecayAlt.P.GermRateSplit.qU_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:27:07.027842+00:00
-- url     : https://prove2.me/theorems/6036ac39-5ff3-50e3-8980-d79dda2ed503
-- title:
--   Germ Rate Split: q U coe
-- statement:
--   The Germ Rate Split construction uses the q U coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneSubPowLe.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneSubPowLe.lean#L17-L18

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
import Definitions.hex_5e.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneSubPowLe
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section

theorem Formalism.FourierDecayAlt.P.GermRateSplit.qU_coe (N : ℕ) : (((Real.toNNReal (‖U.betaU‖ / (2 * Real.pi)) ^ N : NNReal) : ℝ) : ℂ) = ((qU ^ N : ℝ) : ℂ) := by sorry
