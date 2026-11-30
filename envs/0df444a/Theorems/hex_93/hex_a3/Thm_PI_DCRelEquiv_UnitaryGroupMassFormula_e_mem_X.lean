-- Prove2me | Theorems.hex_93.hex_a3.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_e_mem_X
-- name    : PI.DCRelEquiv.UnitaryGroupMassFormula.e_mem_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:03:22.168052+00:00
-- url     : https://prove2.me/theorems/93a3f730-f4f0-4e71-abed-7c6bb8a6f38d
-- title:
--   Unitary Group Mass Formula: e mem X
-- statement:
--   The Unitary Group Mass Formula construction uses the e mem X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L53-L54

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

theorem PI.DCRelEquiv.UnitaryGroupMassFormula.e_mem_X (F : LFlag S r T) (i : Fin r) : F.fl.e i ∈ Xsp F := by sorry
