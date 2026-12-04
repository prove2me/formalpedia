-- Prove2me | Theorems.hex_5b.hex_c8.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_n1_add_le
-- name    : Formalism.FourierDecayAlt.P.CutBP.LatticeNorms.n1_add_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:05:56.205108+00:00
-- url     : https://prove2.me/theorems/5bc83f00-79dd-59ac-a21a-816b710f1ace
-- title:
--   Lattice Norms: n1 add le
-- statement:
--   The Lattice Norms construction uses the n1 add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L18-L22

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

theorem Formalism.FourierDecayAlt.P.CutBP.LatticeNorms.n1_add_le {n : ℕ} (x y : Fin n → ℤ) : N1 (x + y) ≤ N1 x + N1 y := by sorry
