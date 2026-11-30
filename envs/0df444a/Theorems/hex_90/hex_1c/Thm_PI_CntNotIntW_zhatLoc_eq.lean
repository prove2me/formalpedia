-- Prove2me | Theorems.hex_90.hex_1c.Thm_PI_CntNotIntW_zhatLoc_eq
-- name    : PI.CntNotIntW.zhatLoc_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:32:14.03618+00:00
-- url     : https://prove2.me/theorems/901ce0dd-b9ae-404b-9729-224a57878887
-- title:
--   Cnt Not Int W: zhat Loc eq
-- statement:
--   The Cnt Not Int W construction uses the zhat Loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NGDefs.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NGDefs.lean#L53-L59

import Mathlib
import Definitions.hex_04.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NotIntAllOfLoc
import Definitions.hex_e2.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDefs
import Theorems.hex_65.hex_99.Thm_Formalism_L2_SG_CntLocal_zhatLoc_eq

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

theorem PI.CntNotIntW.zhatLoc_eq (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ p, Agree δ M p) (p : PlF D) (Z : MatZ D)
    (a b : Fin (D.R.rS + 1)) :
    ZhatLoc M δ p Z a b = frFac δ p b * frFac δ p a * (D.s.atP p).ιE (Z a b) := by sorry
