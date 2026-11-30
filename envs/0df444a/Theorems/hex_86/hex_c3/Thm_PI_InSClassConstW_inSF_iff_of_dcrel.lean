-- Prove2me | Theorems.hex_86.hex_c3.Thm_PI_InSClassConstW_inSF_iff_of_dcrel
-- name    : PI.InSClassConstW.inSF_iff_of_dcrel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:43:33.556308+00:00
-- url     : https://prove2.me/theorems/86c312d1-1735-5e9c-bbaf-8616d9c5769a
-- title:
--   In SClass Const W: in SF iff of dcrel
-- statement:
--   The In SClass Const W construction uses the in SF iff of dcrel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagClassConstancy/FlagOfInSFRight.lean#L170-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagClassConstancy/FlagOfInSFRight.lean#L170-L197

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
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
open PI PI.InSClassConstW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.InSClassConstW.inSF_iff_of_dcrel {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {x y : LFlag S r T'}
    (h : DCRel Λ F x y) : InSF F x ↔ InSF F y := by sorry
