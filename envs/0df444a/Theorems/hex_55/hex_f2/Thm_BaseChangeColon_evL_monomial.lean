-- Prove2me | Theorems.hex_55.hex_f2.Thm_BaseChangeColon_evL_monomial
-- name    : BaseChangeColon.evL_monomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:12:44.190474+00:00
-- url     : https://prove2.me/theorems/55f2175c-d633-4ef8-8025-da560e75c495
-- title:
--   Base Change Colon: ev L monomial
-- statement:
--   The Base Change Colon construction uses the ev L monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L13-L17

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}

theorem BaseChangeColon.evL_monomial (φ : (σ →₀ ℕ) → ℝ) (μ : σ →₀ ℕ) (c : ℝ) :
    evL φ (monomial μ c) = c * φ μ := by sorry
