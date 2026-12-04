-- Prove2me | Theorems.hex_94.hex_ba.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_norm_psi
-- name    : Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.norm_psi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:17:08.909028+00:00
-- url     : https://prove2.me/theorems/94baf5b3-4592-56c4-bdf9-d632c6b43b7b
-- title:
--   Vandermonde Polynomial Integral: norm psi
-- statement:
--   The Vandermonde Polynomial Integral construction uses the norm psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbSplitPt.lean#L229-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbSplitPt.lean#L229-L232

import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_94.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbSplitPt
import Theorems.hex_e9.hex_cf.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_norm_psi
import Theorems.hex_dc.hex_7b.Thm_Formalism_FourierDecayAlt_P_MeanNormSquaredBound_norm_psi
import Theorems.hex_e2.hex_e3.Thm_Formalism_FourierDecayAlt_P_SmoothnessOnGoodSet_norm_psi
import Theorems.hex_5e.hex_50.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_norm_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.norm_psi (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (g : B.Mat k r) : ‖psi k r z c g‖ = 1 := by sorry
