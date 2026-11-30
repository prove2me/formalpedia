-- Prove2me | Theorems.hex_52.hex_16.Thm_PI_UnitaryGroupMassFormula_QmBorderES_qminor_bS_eq
-- name    : PI.UnitaryGroupMassFormula.QmBorderES.qminor_bS_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:39:28.958796+00:00
-- url     : https://prove2.me/theorems/5216e4b2-c331-4496-b57b-281a584f1ff1
-- title:
--   Qm Border ES: qminor b S eq
-- statement:
--   The Qm Border ES construction uses the qminor b S eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BorderSignIdentity/SkipOneEqSuccAbove.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BorderSignIdentity/SkipOneEqSuccAbove.lean#L49-L52

import Definitions.hex_13.hex_7c.Def_Formalism_PeriodIntegrals_QmBorderES
import Definitions.hex_c0.hex_24.Def_Formalism_PeriodIntegrals_QmColExp
import Definitions.hex_2b.hex_58.Def_Formalism_PeriodIntegrals_QmRowExp
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_39.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BorderSignIdentity_SkipOneEqSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmBorderES

theorem PI.UnitaryGroupMassFormula.QmBorderES.qminor_bS_eq {A : Type} [Ring A] [Algebra ℂ A] {n t : ℕ} (E : Fin n → Fin n → A) (e : Fin n)
    (f : Fin t → Fin n) (b : Fin (t + 1) → Fin n) (u : ℂ) :
    qminor E (PI.bS f e) b u = (((-1 : ℤ) ^ t : ℤ) : A) * qminor E (PI.bE e f) b u := by sorry
