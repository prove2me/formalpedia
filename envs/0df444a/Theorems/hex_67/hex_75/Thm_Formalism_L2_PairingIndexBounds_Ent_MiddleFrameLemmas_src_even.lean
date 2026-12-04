-- Prove2me | Theorems.hex_67.hex_75.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_src_even
-- name    : Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.src_even
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:37:48.497971+00:00
-- url     : https://prove2.me/theorems/67752dcc-f04e-571a-9f9a-4470ddc28090
-- title:
--   Middle Frame Lemmas: src even
-- statement:
--   The Middle Frame Lemmas construction uses the src even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L91-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L91-L107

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
variable {K : Type} [CommRing K] {n : ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.src_even (g gi : Matrix (Fin n) (Fin n) K) (hg : g * gi = 1) (x : Fin n → ℕ → K) (c e : ℕ) (h : Fin c → ℕ)
    (hh : ∀ k, h k ≤ n) :
    rowAct K gi (C ((Matrix.of fun a i : Fin n => x a i.val).det ^ e) * hvE (fun a i => C (x a i)) (yV K n) c h hh) =
      g.det ^ e • (C ((Matrix.of fun a i : Fin n => mulC gi.transpose x a i.val).det ^ e) *
        hvE (fun a i => C (mulC gi.transpose x a i)) (yV K n) c h hh) := by sorry
