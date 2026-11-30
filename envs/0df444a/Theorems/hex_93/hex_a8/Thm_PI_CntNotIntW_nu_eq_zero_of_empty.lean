-- Prove2me | Theorems.hex_93.hex_a8.Thm_PI_CntNotIntW_nu_eq_zero_of_empty
-- name    : PI.CntNotIntW.nu_eq_zero_of_empty
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:21:18.378054+00:00
-- url     : https://prove2.me/theorems/93a84525-131b-5d96-9c13-e2d2c58f5a26
-- title:
--   Cnt Not Int W: nu eq zero of empty
-- statement:
--   The Cnt Not Int W construction uses the nu eq zero of empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/Reduce.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/Reduce.lean#L27-L31

import Mathlib
import Definitions.hex_72.hex_ff.Def_Formalism_PeriodIntegrals_CntLocalParts
import Definitions.hex_b8.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_Reduce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.CntNotIntW.nu_eq_zero_of_empty {D : Formalism.BasicNotions.D7} {T : D.host.E} (T' : D.host.E) (F0 : FlagG (VS D) D.R.rS T)
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (Z : MatZ D) (h : ∀ Λ ∈ what₂, EZ T' F0 Λ Z = ∅) :
    Formalism.L2.SG.CntLocal.nu T' F0 what₂ Z = 0 := by sorry
