-- Prove2me | Theorems.hex_cb.hex_9c.Thm_Formalism_FourierDecayAlt_P_PBH_radical_unipotent_rank_one_apply
-- name    : Formalism.FourierDecayAlt.P.PBH.radical_unipotent_rank_one_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:52:06.053397+00:00
-- url     : https://prove2.me/theorems/cb9c2f8b-f161-5981-9308-10336d38e413
-- title:
--   PBH: radical unipotent rank one apply
-- statement:
--   The PBH construction uses the radical unipotent rank one apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L321-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L321-L326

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

theorem Formalism.FourierDecayAlt.P.PBH.radical_unipotent_rank_one_apply (y : U.RC k 1 ρ) (p q : U.Ix k 1 ρ) :
    U.Rn k 1 ρ y (U.eB k 1 ρ p) (U.eB k 1 ρ q) =
      Matrix.fromBlocks (Matrix.fromBlocks 1 (-(G.wMat 1 * (Matrix.of y.1)ᴴ * Hpk k ρ)) 0 1)
        (Matrix.fromRows (G.wMat 1 * ((-(1 / 2 : ℂ)) • ((Matrix.of y.1)ᴴ * Hpk k ρ * Matrix.of y.1) + U.skewOf y.2))
          (Matrix.of y.1)) (Matrix.fromCols 0 0) 1 p q := by sorry
