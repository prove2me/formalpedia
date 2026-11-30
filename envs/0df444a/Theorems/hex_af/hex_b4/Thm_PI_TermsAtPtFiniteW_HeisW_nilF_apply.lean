-- Prove2me | Theorems.hex_af.hex_b4.Thm_PI_TermsAtPtFiniteW_HeisW_nilF_apply
-- name    : PI.TermsAtPtFiniteW.HeisW.nilF_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:58:21.273459+00:00
-- url     : https://prove2.me/theorems/afb45a97-392b-5c2b-ab14-7d724e0e5a9c
-- title:
--   Heis W: nil F apply
-- statement:
--   The Heis W construction uses the nil F apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/HeisOpHolds.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/HeisOpHolds.lean#L24-L26

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_bd.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_HeisOpHolds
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
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.HeisW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.TermsAtPtFiniteW.HeisW.nilF_apply (e a : Fin r → S.V) (s : Matrix (Fin r) (Fin r) E) (v : S.V) :
    nilF e a s v = ∑ c, (S.hT (e c) v • a c + kap e a s v c • e c) := by sorry
