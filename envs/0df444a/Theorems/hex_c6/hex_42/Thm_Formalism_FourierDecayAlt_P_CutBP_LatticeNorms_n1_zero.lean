-- Prove2me | Theorems.hex_c6.hex_42.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_n1_zero
-- name    : Formalism.FourierDecayAlt.P.CutBP.LatticeNorms.n1_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:06:06.548942+00:00
-- url     : https://prove2.me/theorems/c6420ebe-06f6-547b-828d-69609998c0f3
-- title:
--   Lattice Norms: n1 zero
-- statement:
--   The Lattice Norms construction uses the n1 zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L33-L34

import Definitions.hex_f8.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory Finset
open scoped ENNReal
noncomputable section
open Formalism.FourierDecayAlt.P.CutBP.LatticeNorms

theorem Formalism.FourierDecayAlt.P.CutBP.LatticeNorms.n1_zero {n : ℕ} : N1 (0 : Fin n → ℤ) = 0 := by sorry
