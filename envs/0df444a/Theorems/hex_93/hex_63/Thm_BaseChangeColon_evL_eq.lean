-- Prove2me | Theorems.hex_93.hex_63.Thm_BaseChangeColon_evL_eq
-- name    : BaseChangeColon.evL_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:23:01.18501+00:00
-- url     : https://prove2.me/theorems/93630596-e3ad-430a-88e1-3d4b21e54f1a
-- title:
--   Base Change Colon: ev L eq
-- statement:
--   The Base Change Colon construction uses the ev L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L19-L23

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

theorem BaseChangeColon.evL_eq (φ : (σ →₀ ℕ) → ℝ) (H : MvPolynomial σ ℝ) :
    ∑ μ ∈ H.support, H.coeff μ * φ μ = evL φ H := by sorry
