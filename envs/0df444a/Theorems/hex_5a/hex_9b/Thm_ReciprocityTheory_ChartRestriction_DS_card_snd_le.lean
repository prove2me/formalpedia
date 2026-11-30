-- Prove2me | Theorems.hex_5a.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_card_snd_le
-- name    : ReciprocityTheory.ChartRestriction.DS.card_snd_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:57:43.376037+00:00
-- url     : https://prove2.me/theorems/5a9b5bc1-23a3-41c3-a209-e53e94dfb05d
-- title:
--   DS: card snd le
-- statement:
--   The DS construction uses the card snd le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/KernelLemma.lean#L68-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/KernelLemma.lean#L68-L80

import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
import Definitions.hex_68.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_KernelLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.card_snd_le (ε : Fin n → Bool) (Ph : Finset (Fin n × Fin n))
    (hnc : ∀ x ∈ Ph, ε x.1 ≠ ε x.2) (c : Fin n) :
    (Ph.filter fun x => x.2 = c).card ≤ oppCount ε c := by sorry
