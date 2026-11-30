-- Prove2me | Theorems.hex_80.hex_cb.Thm_Formalism_MainNotions_LeviCoordinates_BData_integral_tr
-- name    : Formalism.MainNotions.LeviCoordinates.BData.integral_tr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:01:29.513389+00:00
-- url     : https://prove2.me/theorems/80cb11fb-55b3-5dbb-97a4-2add6213d5e3
-- title:
--   BData: integral tr
-- statement:
--   The BData construction uses the integral tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentIntegrableOfCoeff.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentIntegrableOfCoeff.lean#L15-L19

import Definitions.hex_84.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FramedTwoCoboundaries
import Definitions.hex_49.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentIntegrableOfCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.MainNotions.LeviCoordinates.BData
variable {X : BData}

theorem Formalism.MainNotions.LeviCoordinates.BData.integral_tr {P : Mat X.k X.r} {ε : Fin (2 * X.r + X.k + 1) → Bool} (hP : IsCayleyU X.k X.r ε P) {c : ℝ≥0∞}
    (hμ : X.μG = c • (Formalism.REAL.muG ε).map (cayleyEmbedding P)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Formalism.QuantumDeterminants.Mt X.k X.r → E) :
    ∫ x, F x ∂X.μG = c.toReal • ∫ g, F (cayleyEmbedding P g) ∂(Formalism.REAL.muG ε) := by sorry
