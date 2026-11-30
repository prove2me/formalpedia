-- Prove2me | Theorems.hex_6a.hex_54.Thm_PI_SupportDatumW_exists_lift
-- name    : PI.SupportDatumW.exists_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:21:37.75708+00:00
-- url     : https://prove2.me/theorems/6a546b38-474b-5250-9987-53fd80f893dd
-- title:
--   Support Datum W: exists lift
-- statement:
--   The Support Datum W construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/ExistsMulOfRangeLe.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/ExistsMulOfRangeLe.lean#L17-L27

import Mathlib
import Definitions.hex_e7.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_ExistsMulOfRangeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SupportDatumW
open Matrix
variable {R : Type} [CommRing R]

theorem PI.SupportDatumW.exists_lift {n : ℕ} (Z Z' : Matrix (Fin n) (Fin n) R)
    (φ : ((Fin n → R) ⧸ LinearMap.range Z.mulVecLin) →ₗ[R]
      ((Fin n → R) ⧸ LinearMap.range Z'.mulVecLin)) :
    ∃ A : Matrix (Fin n) (Fin n) R, ∀ x : Fin n → R,
      Submodule.Quotient.mk (p := LinearMap.range Z'.mulVecLin) (A *ᵥ x) =
        φ (Submodule.Quotient.mk x) := by sorry
