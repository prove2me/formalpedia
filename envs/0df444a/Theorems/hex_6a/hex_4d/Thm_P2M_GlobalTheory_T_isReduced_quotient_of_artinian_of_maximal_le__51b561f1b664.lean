-- Prove2me | Theorems.hex_6a.hex_4d.Thm_P2M_GlobalTheory_T_isReduced_quotient_of_artinian_of_maximal_le__51b561f1b664
-- name    : P2M_GlobalTheory_T_isReduced_quotient_of_artinian_of_maximal_le__51b561f1b664
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:54.744105+00:00
-- url     : https://prove2.me/theorems/6a4d9de7-deb6-54f6-bf2f-a24881ae0f13
-- title:
--   P2 M Global Theory T is Reduced quotient of artinian of maximal le  51b561f1b664: P2 M Global Theory T is Reduced quotient of artinian of maximal le  51b561f1b664
-- statement:
--   The P2 M Global Theory T is Reduced quotient of artinian of maximal le  51b561f1b664 construction uses the P2 M Global Theory T is Reduced quotient of artinian of maximal le  51b561f1b664 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsReducedQuotientOfArtinianOfMaximalLeStatement.lean#L5-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsReducedQuotientOfArtinianOfMaximalLeStatement.lean#L5-L7

import Mathlib
import Definitions.hex_d8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsReducedQuotientOfArtinianOfMaximalLe
import Mathlib
import Definitions.hex_ee.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsReducedQuotientOfArtinianOfMaximalLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isReduced_quotient_of_artinian_of_maximal_le__51b561f1b664 : ∀ (A : Type) [CommRing A] (I : Ideal A), IsArtinianRing (A ⧸ I) →
    (∀ m : Ideal A, m.IsMaximal → I ≤ m → m ≤ I ⊔ m ^ 2) → IsReduced (A ⧸ I) := by sorry

alias «GlobalTheory».«T».«isReduced_quotient_of_artinian_of_maximal_le'» := P2M_GlobalTheory_T_isReduced_quotient_of_artinian_of_maximal_le__51b561f1b664
