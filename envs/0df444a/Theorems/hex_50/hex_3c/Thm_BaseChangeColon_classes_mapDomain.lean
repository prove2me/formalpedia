-- Prove2me | Theorems.hex_50.hex_3c.Thm_BaseChangeColon_classes_mapDomain
-- name    : BaseChangeColon.classes_mapDomain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:22:44.368389+00:00
-- url     : https://prove2.me/theorems/503ced8c-c8a4-4b8a-8731-164cebea0db0
-- title:
--   Base Change Colon: classes map Domain
-- statement:
--   The Base Change Colon construction uses the classes map Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L35-L37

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

theorem BaseChangeColon.classes_mapDomain (e : σ → σ') (cls : σ' → G) (μ : σ →₀ ℕ) :
    ((μ.mapDomain e).toMultiset.map cls).toList = (μ.toMultiset.map (cls ∘ e)).toList := by sorry
