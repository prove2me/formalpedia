-- Prove2me | Theorems.hex_d4.hex_d9.Thm_PI_LocMassTypW_WKUP_hform_smul
-- name    : PI.LocMassTypW.WKUP.hform_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:01:24.114021+00:00
-- url     : https://prove2.me/theorems/d4d9a0d5-cd92-4dbd-b9bb-17352ad2d900
-- title:
--   WKUP: hform smul
-- statement:
--   The WKUP construction uses the hform smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/KUnip1Of.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/KUnip1Of.lean#L11-L17

import Definitions.hex_21.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WittGen
import Definitions.hex_a1.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_HermitianFormStandardFrameVanishes
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
import Definitions.hex_61.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_KUnip1Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW PI.LocMassTypW.WKUP
open Matrix

theorem PI.LocMassTypW.WKUP.hform_smul {A : Type} [CommRing A] {n : ℕ} (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A)
    (α β : A) (x y : Fin n → A) :
    Formalism.UG.hform σ J (α • x) (β • y) = σ α * β * Formalism.UG.hform σ J x y := by sorry
