-- Prove2me | Theorems.hex_cb.hex_1c.Thm_PI_UnitaryGroupMassFormula_CntFormula_fr_ic_free
-- name    : PI.UnitaryGroupMassFormula.CntFormula.fr_ic_free
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:55:30.047962+00:00
-- url     : https://prove2.me/theorems/cb1c322d-7894-544e-aa12-de8b308c04e2
-- title:
--   Cnt Formula: fr ic free
-- statement:
--   The Cnt Formula construction uses the fr ic free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/FrIcFree.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/FrIcFree.lean#L11-L30

import Mathlib
import Definitions.hex_f7.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFR
import Definitions.hex_1d.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FrIcFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S
open ValuativeRel

theorem PI.UnitaryGroupMassFormula.CntFormula.fr_ic_free {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E]
    [Algebra F E] [TopologicalSpace E] (L : Loc.LocE F E) (hl : IsNonarchimedeanLocalField F)
    (hc : CharZero F) (hE : ∀ x : E, x ≠ 0 → IsUnit x) :
    Module.Free 𝒪[F] (integralClosure 𝒪[F] E) ∧ Module.Finite 𝒪[F] (integralClosure 𝒪[F] E) ∧
      Module.finrank 𝒪[F] (integralClosure 𝒪[F] E) = 2 := by sorry
