-- Prove2me | Theorems.hex_b5.hex_f6.Thm_PI_FHS_fockInner_eq_sum_left
-- name    : PI.FHS.fockInner_eq_sum_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:29:18.446888+00:00
-- url     : https://prove2.me/theorems/b5f6739c-87f8-47d6-8341-d289ec4d117f
-- title:
--   FHS: fock Inner eq sum left
-- statement:
--   The FHS construction uses the fock Inner eq sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockHarmonicSplitting/FockInnerSelfReNonneg.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockHarmonicSplitting/FockInnerSelfReNonneg.lean#L57-L60

import Definitions.hex_f4.hex_a0.Def_Formalism_PeriodIntegrals_JointBlockShapes_MinusPart
import Definitions.hex_65.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockHarmonicSplitting_FockInnerSelfReNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PI PI.FHS
variable {σ : Type*}

theorem PI.FHS.fockInner_eq_sum_left (P Q : MvPolynomial σ ℂ) (S : Finset (σ →₀ ℕ))
    (hS : P.support ⊆ S) :
    FockH1Action.fockInner P Q = ∑ α ∈ S, (starRingEnd ℂ) (coeff α P) * coeff α Q * wt α := by sorry
