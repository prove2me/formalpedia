-- Prove2me | Theorems.hex_b3.hex_9e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_isom_app
-- name    : PI.DCRelEquiv.UnitaryGroupMassFormula.isom_app
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:55:06.728109+00:00
-- url     : https://prove2.me/theorems/b39eca06-7e24-4cee-bfd8-ac50d02e07fe
-- title:
--   Unitary Group Mass Formula: isom app
-- statement:
--   The Unitary Group Mass Formula construction uses the isom app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L59-L61

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem PI.DCRelEquiv.UnitaryGroupMassFormula.isom_app {g : S.V ≃ₗ[E] S.V} (h : g ∈ Formalism.HermitianLatticesTheory.isom S.hT) (x y : S.V) :
    S.hT (g x) (g y) = S.hT x y := by sorry
