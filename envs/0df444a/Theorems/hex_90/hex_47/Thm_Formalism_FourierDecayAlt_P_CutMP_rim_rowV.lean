-- Prove2me | Theorems.hex_90.hex_47.Thm_Formalism_FourierDecayAlt_P_CutMP_rim_rowV
-- name    : Formalism.FourierDecayAlt.P.CutMP.rim_rowV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:46:03.433712+00:00
-- url     : https://prove2.me/theorems/90478c1c-8b54-5c80-b9d6-4c646047cc13
-- title:
--   Cut MP: rim row V
-- statement:
--   The Cut MP construction uses the rim row V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMRealInv.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMRealInv.lean#L36-L46

import Definitions.hex_66.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpM
import Definitions.hex_88.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPRealInv
import Definitions.hex_ce.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRealInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.rim_rowV (z : Fin (2 * r + k + 1) → ℂ) (J : Fin (r + k) → Fin (2 * r + k + 1)) (p q : Fin (2 * r + k + 1)) :
    U.IsPolyDeg 1 (fun g => rowV k r z g J p q) := by sorry
