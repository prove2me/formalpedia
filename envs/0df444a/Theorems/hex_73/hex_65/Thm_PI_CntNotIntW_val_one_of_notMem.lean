-- Prove2me | Theorems.hex_73.hex_65.Thm_PI_CntNotIntW_val_one_of_notMem
-- name    : PI.CntNotIntW.val_one_of_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:42:59.311884+00:00
-- url     : https://prove2.me/theorems/7365eb62-d95e-5403-800d-a318fe427c3a
-- title:
--   Cnt Not Int W: val one of not Mem
-- statement:
--   The Cnt Not Int W construction uses the val one of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NGDiff.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NGDiff.lean#L24-L35

import Mathlib
import Definitions.hex_2f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_FrIntGOfDelta
import Definitions.hex_ae.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_ValOneOfNotMem
import Definitions.hex_d5.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDiff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
variable {D : Formalism.BasicNotions.D7}

theorem PI.CntNotIntW.val_one_of_notMem (p : PlF D) (d : 𝓞 D.host.F) (hd : d ∉ p.asIdeal) :
    valuation (D.s.atP p).Fp ((D.s.atP p).ιF (algebraMap (𝓞 D.host.F) D.host.F d)) = 1 := by sorry
