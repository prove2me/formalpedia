-- Prove2me | Theorems.hex_b8.hex_18.Thm_Formalism_FourierDecayAlt_P_PBH_corner_matrix_zero_size_eq
-- name    : Formalism.FourierDecayAlt.P.PBH.corner_matrix_zero_size_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:52:12.19215+00:00
-- url     : https://prove2.me/theorems/b818bab6-f63f-5489-b3e6-34ceaf199e47
-- title:
--   PBH: corner matrix zero size eq
-- statement:
--   The PBH construction uses the corner matrix zero size eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L614-L616
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L614-L616

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
open Dx2.Split

theorem Formalism.FourierDecayAlt.P.PBH.corner_matrix_zero_size_eq (a : Fin 0 → Fin j → ℂ) (b : Fin j → Fin 0 → ℂ) (H : Matrix (Fin j) (Fin j) ℂ)
    (Z : Matrix (Fin 0) (Fin 0) ℂ) : U.Zj a b H Z = H := by sorry
