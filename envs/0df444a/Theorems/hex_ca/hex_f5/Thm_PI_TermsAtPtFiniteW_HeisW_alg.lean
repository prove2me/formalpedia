-- Prove2me | Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg
-- name    : PI.TermsAtPtFiniteW.HeisW.alg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:58:15.123611+00:00
-- url     : https://prove2.me/theorems/caf5238a-9ae5-5d02-a09f-ad81c3cfb8ed
-- title:
--   Heis W: alg
-- statement:
--   The Heis W construction uses the alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/HeisOpHolds.lean#L63-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/HeisOpHolds.lean#L63-L87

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

theorem PI.TermsAtPtFiniteW.HeisW.alg (p q P Q : Fin r → E) (s G : Matrix (Fin r) (Fin r) E)
    (h : ∀ c d, s c d + star (s d c) = -G c d) :
    (∑ c, (p c * Q c + (-P c + ∑ d, star (s c d) * p d) * q c)) +
      (∑ c, (q c * P c + (-Q c + ∑ d, s c d * q d) * p c)) + ∑ c, ∑ d, p c * q d * G c d = 0 := by sorry
