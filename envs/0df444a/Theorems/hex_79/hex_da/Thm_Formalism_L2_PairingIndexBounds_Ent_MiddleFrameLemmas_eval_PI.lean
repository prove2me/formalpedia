-- Prove2me | Theorems.hex_79.hex_da.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_eval_PI
-- name    : Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.eval_PI
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:37:45.245161+00:00
-- url     : https://prove2.me/theorems/79da598e-a31c-5c50-9a71-03d626f7397e
-- title:
--   Middle Frame Lemmas: eval PI
-- statement:
--   The Middle Frame Lemmas construction uses the eval PI property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L434-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L434-L443

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.eval_PI (j : ℕ) (Ist : X.ColCh j) (i0 : X.Pl → ℕ) (xK : X.FrI j → Kc) (d0 : X.ZA j → Kc) :
    eval d0 (map (eval₂Hom (Int.castRingHom Kc) xK) (X.PI j Ist i0)) =
      ∏ b : BX X, ∏ k : Fin (cX X j b), ((p : Kc) ^ (X.colExp j Ist i0 b.1 b.2 k.val) *
        (Matrix.of fun i i' : Fin (X.colHt b.1 (j + 1) b.2 k.val) =>
          mulC (dM X Kc j b d0).transpose (xB X j xK b) (Ist b.1 b.2 k.val i'.val) i.val).det) := by sorry
