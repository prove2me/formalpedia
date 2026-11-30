-- Prove2me | Theorems.hex_87.hex_4d.Thm_Formalism_MainNotions_S_Pv_Mom_bessel_twist
-- name    : Formalism.MainNotions.S.Pv.Mom.bessel_twist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:06:04.900182+00:00
-- url     : https://prove2.me/theorems/874dea86-d13b-41cc-ab5a-4822f1d57a35
-- title:
--   Mom: bessel twist
-- statement:
--   The Mom construction uses the bessel twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomBf.lean#L20-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomBf.lean#L20-L62

import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_be.hex_14.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomBf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]

theorem Formalism.MainNotions.S.Pv.Mom.bessel_twist (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H))
    (hone : σ 1 = 1)
    (hmul : ∀ x ∈ UH (Hpk k r), ∀ y ∈ UH (Hpk k r), σ (x * y) = (σ x).comp (σ y))
    (hiso : ∀ x ∈ UH (Hpk k r), ∀ v, ‖σ x v‖ = ‖v‖)
    {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {c : ℂ}
    {π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp)} {B : H → Wp}
    (hB : IsBesselMapSm z (psi k r z c) σ π B) :
    IsBesselMapSm z (psi k r z (c * -Complex.I)) σ π (fun v => B (σ (twT k r) v)) := by sorry
