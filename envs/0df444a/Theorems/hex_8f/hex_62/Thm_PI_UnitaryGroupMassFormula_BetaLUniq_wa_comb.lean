-- Prove2me | Theorems.hex_8f.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_wa_comb
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.wa_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:31:03.4359+00:00
-- url     : https://prove2.me/theorems/8f628503-55da-4ef1-be16-3fe70fa7f285
-- title:
--   Beta LUniq: wa comb
-- statement:
--   The Beta LUniq construction uses the wa comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/WAniso.lean#L106-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/WAniso.lean#L106-L116

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_fc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_WAniso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (τ : E →+* ℂ)
variable {S τ}

theorem PI.UnitaryGroupMassFormula.BetaLUniq.wa_comb (hτ : ∀ a : E, τ (star a) = starRingEnd ℂ (τ a)) {m : ℕ} (x : Fin m → ℂ)
    (u : Fin m → S.V) :
    star (∑ k, x k • wa_cv S τ (u k)) ⬝ᵥ ((S.gram.map τ) *ᵥ ∑ l, x l • wa_cv S τ (u l)) =
      ∑ k, ∑ l, starRingEnd ℂ (x k) * x l * τ (S.hT (u k) (u l)) := by sorry
