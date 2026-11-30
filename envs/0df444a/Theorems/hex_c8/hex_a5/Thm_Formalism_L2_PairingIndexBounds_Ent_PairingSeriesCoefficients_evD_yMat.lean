-- Prove2me | Theorems.hex_c8.hex_a5.Thm_Formalism_L2_PairingIndexBounds_Ent_PairingSeriesCoefficients_evD_yMat
-- name    : Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients.evD_yMat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:42:03.144631+00:00
-- url     : https://prove2.me/theorems/c8a521c2-593c-558e-a8a3-6c5ac0a32d6e
-- title:
--   Pairing Series Coefficients: ev D y Mat
-- statement:
--   The Pairing Series Coefficients construction uses the ev D y Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/TransposedFrameImageBlockwiseHolds.lean#L158-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/TransposedFrameImageBlockwiseHolds.lean#L158-L165

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_28.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_TransposedFrameImageBlockwiseHolds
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
open Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)

theorem Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients.evD_yMat (b : BX X) (d0 : X.ZA j → Kc) :
    (yMat X Kc j b.1 b.2).map (evD X Kc j d0) =
      (yV Kc (NJ X (j + 1))).map ((rename (emX X (j + 1) b) :
        MvPolynomial (Fin (NJ X (j + 1)) × Fin (NJ X (j + 1))) Kc →ₐ[Kc] XspC (X.Pj (j + 1)) Kc) :
        MvPolynomial (Fin (NJ X (j + 1)) × Fin (NJ X (j + 1))) Kc →+* XspC (X.Pj (j + 1)) Kc) := by sorry
