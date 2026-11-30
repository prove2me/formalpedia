-- Prove2me | Theorems.hex_95.hex_c7.Thm_PI_SupportDatumW_Hm_add
-- name    : PI.SupportDatumW.Hm_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:26:54.375416+00:00
-- url     : https://prove2.me/theorems/95c7265a-3c2f-5bf3-9543-cf7ba9a68dd6
-- title:
--   Support Datum W: Hm add
-- statement:
--   The Support Datum W construction uses the Hm add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/PowModTwoOfSq.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/PowModTwoOfSq.lean#L76-L80

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_30.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_PowModTwoOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.SupportDatumW.Hm_add (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (p : PlF D) (a m m' : ℕ) :
    Hm D δ p a (m + m') = Hm D δ p a m * Hm D δ p (a + m) m' := by sorry
