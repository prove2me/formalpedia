-- Prove2me | Theorems.hex_49.hex_25.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_mu_nonneg
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.mu_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:19:02.635497+00:00
-- url     : https://prove2.me/theorems/4925ada3-95cd-5a16-96af-5a45ea2cd3c3
-- title:
--   T: mu nonneg
-- statement:
--   The T construction uses the mu nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/NegDminusLeMu.lean#L19-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/NegDminusLeMu.lean#L19-L39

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.mu_nonneg (P : PPath n N LL dd) :
    ∀ (s : ℕ) (hs : s < N + 1) (m : Fin n), m.val + s < n → 0 ≤ P.mu ⟨s, hs⟩ m := by sorry
