-- Prove2me | Theorems.hex_d0.hex_42.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_wa_neg_dim
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.wa_neg_dim
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:29:33.829984+00:00
-- url     : https://prove2.me/theorems/d04207ca-e5f9-548d-8fee-6db5c96624d9
-- title:
--   Beta LUniq: wa neg dim
-- statement:
--   The Beta LUniq construction uses the wa neg dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/WAniso.lean#L40-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/WAniso.lean#L40-L82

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
variable {n : Type} [Fintype n] [DecidableEq n]

theorem PI.UnitaryGroupMassFormula.BetaLUniq.wa_neg_dim {p q m : ℕ} (J : Matrix n n ℂ) (Q : Matrix n (Fin p ⊕ Fin q) ℂ)
    (hQ : Qᴴ * J * Q = Formalism.UG.Jpq p q) (hc : Fintype.card n = p + q) (V : Fin m → n → ℂ)
    (hV : ∀ x : Fin m → ℂ, ∑ k, x k • V k = 0 → x = 0)
    (hneg : ∀ x : Fin m → ℂ, (star (∑ k, x k • V k) ⬝ᵥ (J *ᵥ ∑ k, x k • V k)).re ≤ 0) :
    m ≤ q := by sorry
