-- Prove2me | Theorems.hex_6f.hex_70.Thm_PI_UnitaryGroupMassFormula_CntFormula_form_snd
-- name    : PI.UnitaryGroupMassFormula.CntFormula.form_snd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:55:34.739803+00:00
-- url     : https://prove2.me/theorems/6f70526a-c2b0-5fea-85fc-e876f120351e
-- title:
--   Cnt Formula: form snd
-- statement:
--   The Cnt Formula construction uses the form snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DoubleSumEqDotProduct.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DoubleSumEqDotProduct.lean#L65-L75

import Mathlib
import Definitions.hex_23.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSC
import Definitions.hex_c9.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DoubleSumEqDotProduct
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
open Formalism.MainNotions.S ValuativeRel Matrix
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem PI.UnitaryGroupMassFormula.CntFormula.form_snd {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
    (e : E ≃ₐ[F] F × F) (he : ∀ x, e (M.L.cj x) = (e x).swap) {n : ℕ} (β : Module.Basis (Fin n) E V)
    (x y : V) : (e (H.h x y)).2 = (sig e β y).1 ⬝ᵥ (amat H e β *ᵥ (sig e β x).2) := by sorry
