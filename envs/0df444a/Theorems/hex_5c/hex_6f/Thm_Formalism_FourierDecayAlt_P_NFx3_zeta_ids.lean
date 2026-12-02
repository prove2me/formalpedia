-- Prove2me | Theorems.hex_5c.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx3_zeta_ids
-- name    : Formalism.FourierDecayAlt.P.NFx3.zeta_ids
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:47:24.742064+00:00
-- url     : https://prove2.me/theorems/5c6f00ae-69a5-5574-a0a4-360e026a7cbb
-- title:
--   NFx3: zeta ids
-- statement:
--   The NFx3 construction uses the zeta ids property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L605-L640
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L605-L640

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.NFx3.zeta_ids (hZ : Q.ZetaComm) (hz : inWb k r z) (hz' : inWb k r z') (X : ActualOps k r z z' π π') (Y : ℂ) :
    X.t Y 1 0 * X.fn 0 = X.fn 0 * X.t Y 1 0 - X.t Y 1 1 ∧ X.t Y 1 1 * X.fn 0 = X.fn 0 * X.t Y 1 1 ∧
    X.t Y 0 1 * X.fn 0 = X.fn 0 * X.t Y 0 1 ∧ X.t Y 0 1 * X.fn 2 = X.fn 2 * X.t Y 0 1 + X.t Y 1 1 ∧
    X.t Y 1 0 * X.fn 2 = X.fn 2 * X.t Y 1 0 ∧ X.t Y 1 1 * X.fn 2 = X.fn 2 * X.t Y 1 1 := by sorry
