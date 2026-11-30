-- Prove2me | Theorems.hex_7f.hex_d1.Thm_PI_UnitaryGroupMassFormula_CntFormula_fr_act
-- name    : PI.UnitaryGroupMassFormula.CntFormula.fr_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:32:24.172158+00:00
-- url     : https://prove2.me/theorems/7fd1c475-3baf-5913-b454-532e11216a72
-- title:
--   Cnt Formula: fr act
-- statement:
--   The Cnt Formula construction uses the fr act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/UnipotentIntegralPreservesLattice.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/UnipotentIntegralPreservesLattice.lean#L77-L79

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

theorem PI.UnitaryGroupMassFormula.CntFormula.fr_act (D : Formalism.BasicNotions.D7) (n : (VS D).V ≃ₗ[D.host.E] (VS D).V) (x : (Fin D.R.rS → (VS D).V) × (VS D).V)
    (b : Fin (D.R.rS + 1)) : fr D (act D n x) b = n (fr D x b) := by sorry
