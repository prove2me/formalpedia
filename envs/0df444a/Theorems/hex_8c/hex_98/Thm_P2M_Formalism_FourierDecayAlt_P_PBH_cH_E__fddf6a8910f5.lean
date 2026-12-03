-- Prove2me | Theorems.hex_8c.hex_98.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_cH_E__fddf6a8910f5
-- name    : P2M_Formalism_FourierDecayAlt_P_PBH_cH_E__fddf6a8910f5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:52:09.421163+00:00
-- url     : https://prove2.me/theorems/8c982144-bca6-5b4c-9d27-988968b03954
-- title:
--   P2 M Formalism Fourier Decay Alt P PBH c H E  fddf6a8910f5: P2 M Formalism Fourier Decay Alt P PBH c H E  fddf6a8910f5
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBH c H E  fddf6a8910f5 construction uses the P2 M Formalism Fourier Decay Alt P PBH c H E  fddf6a8910f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L104-L107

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

theorem P2M_Formalism_FourierDecayAlt_P_PBH_cH_E__fddf6a8910f5 (x : U.RC k j (1 + ρ)) (a : Fin j) :
    ((Matrix.of x.1)ᴴ * Hpk k (1 + ρ)) a (U.eB k 1 ρ (Sum.inr 0)) = star (ct x a) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBH».«cH_E'» := P2M_Formalism_FourierDecayAlt_P_PBH_cH_E__fddf6a8910f5
