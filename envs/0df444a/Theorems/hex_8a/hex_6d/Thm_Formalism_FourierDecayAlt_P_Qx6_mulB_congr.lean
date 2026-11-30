-- Prove2me | Theorems.hex_8a.hex_6d.Thm_Formalism_FourierDecayAlt_P_Qx6_mulB_congr
-- name    : Formalism.FourierDecayAlt.P.Qx6.mulB_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:38:44.351825+00:00
-- url     : https://prove2.me/theorems/8a6ddd8d-b013-5ec2-8a68-d09827231aac
-- title:
--   Qx6: mul B congr
-- statement:
--   The Qx6 construction uses the mul B congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L447-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L447-L457

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}

theorem Formalism.FourierDecayAlt.P.Qx6.mulB_congr (ho : IsOpen (UU Dc)) {a a' : Fn k r ℂ} (ha : SmoothFam k r L (UU Dc) a)
    (ha' : SmoothFam k r L (UU Dc) a') (h : ∀ c ∈ OmX r, ∀ g ∈ Glev k r L, g ∈ Dc c → a c g = a' c g) :
    mulB E L ho a = mulB E L ho a' := by sorry
