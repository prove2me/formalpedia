-- Prove2me | Theorems.hex_68.hex_f5.Thm_GlobalTheory_SeqCx_RowLink_mem_splitSeq_iff
-- name    : GlobalTheory.SeqCx.RowLink.mem_splitSeq_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:28:21.888849+00:00
-- url     : https://prove2.me/theorems/68f5ce34-281f-5221-80d0-a076f0e9ec77
-- title:
--   Row Link: mem split Seq iff
-- statement:
--   The Row Link construction uses the mem split Seq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsSplitSeqLinkInOrthogonalEqLinkIn.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsSplitSeqLinkInOrthogonalEqLinkIn.lean#L12-L27

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_53.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsSplitSeqLinkInOrthogonalEqLinkIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.RowLink
variable {R : Type} [CommRing R] {N : ℕ}

theorem GlobalTheory.SeqCx.RowLink.mem_splitSeq_iff (l : List ((Fin N → R) × (Fin N → R))) :
    l ∈ splitSeq R N ↔ (∀ y ∈ l, y.2 ⬝ᵥ y.1 = 1) ∧ l.Pairwise Orth := by sorry
