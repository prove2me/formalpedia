-- Prove2me | Theorems.hex_a7.hex_f9.Thm_PI_CntNotIntW_frFac_last
-- name    : PI.CntNotIntW.frFac_last
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:21:15.953633+00:00
-- url     : https://prove2.me/theorems/a7f9859b-2436-58c1-84d7-d6627d1800ba
-- title:
--   Cnt Not Int W: fr Fac last
-- statement:
--   The Cnt Not Int W construction uses the fr Fac last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NGDefs.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NGDefs.lean#L36-L39

import Mathlib
import Definitions.hex_04.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NotIntAllOfLoc
import Definitions.hex_e2.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDefs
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
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.CntNotIntW.frFac_last (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (p : PlF D) :
    frFac δ p (Fin.last D.R.rS) = 1 := by sorry
