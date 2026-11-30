-- Prove2me | Theorems.hex_57.hex_5d.Thm_PI_UnitaryGroupMassFormula_CntFormula_unipotentIntegral_fixes_flag
-- name    : PI.UnitaryGroupMassFormula.CntFormula.unipotentIntegral_fixes_flag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:56:04.443812+00:00
-- url     : https://prove2.me/theorems/575d1a9f-4c0f-5dbd-bd0a-b548d3b1a52e
-- title:
--   Cnt Formula: unipotent Integral fixes flag
-- statement:
--   The Cnt Formula construction uses the unipotent Integral fixes flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/UnipotentIntegralPreservesLattice.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/UnipotentIntegralPreservesLattice.lean#L81-L85

import Mathlib
import Definitions.hex_f7.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFDefs
import Definitions.hex_b7.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnipotentIntegralPreservesLattice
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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.unipotentIntegral_fixes_flag (D : Formalism.BasicNotions.D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) {n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hn : n ∈ N0 F0 Λ)
    (a : Fin (D.R.rS + 1)) : n (F0.fvec a) = F0.fvec a := by sorry
