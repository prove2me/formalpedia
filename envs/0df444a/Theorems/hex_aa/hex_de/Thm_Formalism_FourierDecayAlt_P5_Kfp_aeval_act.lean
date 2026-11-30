-- Prove2me | Theorems.hex_aa.hex_de.Thm_Formalism_FourierDecayAlt_P5_Kfp_aeval_act
-- name    : Formalism.FourierDecayAlt.P5.Kfp.aeval_act
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:42:22.393395+00:00
-- url     : https://prove2.me/theorems/aadeeef8-530b-4a80-afab-e73235176317
-- title:
--   Kfp: aeval act
-- statement:
--   The Kfp construction uses the aeval act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DiagonalTransferAction.lean#L204-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DiagonalTransferAction.lean#L204-L228

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_01.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticFormTwoTwo_RadialDecompositionOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.Kfp
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)}
  {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P5.Kfp.aeval_act (T : Module.End ℂ (RadSp k r z z' π π')) (C : Module.End ℂ Wq) {c : Fin r → ℂ} {g : Mx k r}
    (hT : ∀ (Ψ : RadSp k r z z' π π') (v : Wq),
      ((T Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g v = (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g (C v))
    (p : Polynomial ℂ) : ∀ (Ψ : RadSp k r z z' π π') (v : Wq),
      ((Polynomial.aeval T p Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g v =
        (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g (Polynomial.aeval C p v) := by sorry
