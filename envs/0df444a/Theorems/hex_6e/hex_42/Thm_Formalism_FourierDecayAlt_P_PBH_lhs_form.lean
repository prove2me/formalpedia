-- Prove2me | Theorems.hex_6e.hex_42.Thm_Formalism_FourierDecayAlt_P_PBH_lhs_form
-- name    : Formalism.FourierDecayAlt.P.PBH.lhs_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:52:15.579376+00:00
-- url     : https://prove2.me/theorems/6e42aba1-4203-5742-b36b-15f7bbbf3311
-- title:
--   PBH: lhs form
-- statement:
--   The PBH construction uses the lhs form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L123-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L123-L129

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_29.hex_6e.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_lhs_form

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

theorem Formalism.FourierDecayAlt.P.PBH.lhs_form (A : B.Mat k (1 + ρ)) (x : U.RC k j (1 + ρ)) :
    U.embG k j (1 + ρ) A * U.Rn k j (1 + ρ) x =
      U.blk3 1 (-(G.wMat j * (Matrix.of x.1)ᴴ * Hpk k (1 + ρ)))
        (G.wMat j * ((-(1 / 2 : ℂ)) • ((Matrix.of x.1)ᴴ * Hpk k (1 + ρ) * Matrix.of x.1) + U.skewOf x.2))
        0 A (A * Matrix.of x.1) 0 0 1 := by sorry
