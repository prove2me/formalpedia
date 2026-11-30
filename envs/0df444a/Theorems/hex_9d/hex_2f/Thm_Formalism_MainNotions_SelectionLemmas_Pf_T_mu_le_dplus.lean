-- Prove2me | Theorems.hex_9d.hex_2f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_mu_le_dplus
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.mu_le_dplus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:19:17.644535+00:00
-- url     : https://prove2.me/theorems/9d2f49f8-dcf8-533a-b762-c1347632043d
-- title:
--   T: mu le dplus
-- statement:
--   The T construction uses the mu le dplus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/NegDminusLeMu.lean#L93-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/NegDminusLeMu.lean#L93-L126

import Definitions.hex_bb.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AtypicalPathSmallWeight
import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n N : ℕ} {LL : Letters (Fin N)} {dd : Fin N → ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.mu_le_dplus (P : PPath n N LL dd) :
    ∀ (s : ℕ) (hs : s < N + 1) (m : Fin n), P.mu ⟨s, hs⟩ m ≤ (dplus LL dd s : ℤ) := by sorry
