-- Prove2me | Theorems.hex_5d.hex_b3.Thm_Formalism_L2_PairingIndexBounds_Ent_PairingSeriesCoefficients_PI_good
-- name    : Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients.PI_good
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:41:59.090722+00:00
-- url     : https://prove2.me/theorems/5db36468-c116-5c8b-aa2d-796ddce87f59
-- title:
--   Pairing Series Coefficients: PI good
-- statement:
--   The Pairing Series Coefficients construction uses the PI good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/TransposedFrameImageBlockwiseHolds.lean#L242-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/TransposedFrameImageBlockwiseHolds.lean#L242-L245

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (j : ℕ)

theorem Formalism.L2.PairingIndexBounds.Ent.PairingSeriesCoefficients.PI_good (I : X.ColCh j) (i0 : X.Pl → ℕ) (n : X.ZA j →₀ ℕ) (hn : coeff n (X.PI j I i0) ≠ 0) : GoodDeg X j n := by sorry
