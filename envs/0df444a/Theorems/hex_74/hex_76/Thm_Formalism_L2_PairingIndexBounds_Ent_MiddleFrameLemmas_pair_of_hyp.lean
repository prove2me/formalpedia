-- Prove2me | Theorems.hex_74.hex_76.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_pair_of_hyp
-- name    : Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.pair_of_hyp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:37:48.645393+00:00
-- url     : https://prove2.me/theorems/7476c896-7d17-5417-bc40-c58c62d91385
-- title:
--   Middle Frame Lemmas: pair of hyp
-- statement:
--   The Middle Frame Lemmas construction uses the pair of hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L471-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L471-L480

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc] [CharZero Kc]

theorem Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.pair_of_hyp (hB : XB) (hG : XG) (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) (φ : Frm X j La La') (P : DA X Kc j)
    (f : MvPowerSeries (X.ZA j) Kc) (T' : XspC (X.Pj (j + 1)) Kc) (κ : Kc) (Ist : X.ColCh j) (i0 : X.Pl → ℕ) (xK : X.FrI j → Kc)
    (h : ∀ d0 : X.ZA j → Kc, fockR (evD X Kc j (fun y => ∑ z, bc Kc φ z y * d0 z) P) T' =
      κ * eval d0 (map (eval₂Hom (Int.castRingHom Kc) xK) (X.PI j Ist i0))) :
    fockR (pairD X Kc j P (linSub (bc Kc φ) f)) T' = κ * eval xK (applyD (X.PI j Ist i0) f) := by sorry
