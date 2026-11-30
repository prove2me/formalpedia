-- Prove2me | Theorems.hex_50.hex_e8.Thm_PI_FlagFrameDeterminants_e_mem_xa
-- name    : PI.FlagFrameDeterminants.e_mem_xa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:43:38.202124+00:00
-- url     : https://prove2.me/theorems/50e84cb1-0200-5333-9149-9e5785ef4391
-- title:
--   Flag Frame Determinants: e mem xa
-- statement:
--   The Flag Frame Determinants construction uses the e mem xa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/FrameB.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/FrameB.lean#L54-L55

import Mathlib
import Definitions.hex_48.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameA
import Definitions.hex_13.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.FlagFrameDeterminants
open Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.IsoDetDefs
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T : E}

theorem PI.FlagFrameDeterminants.e_mem_xa (F : FlagG S r T) {j : ℕ} (a : Fin r) (ha : a.val < j) : F.e a ∈ F.Xa j := by sorry
