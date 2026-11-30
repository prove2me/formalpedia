-- Prove2me | Theorems.hex_82.hex_95.Thm_GlobalTheory_SeqCx_RowLink_dot_corr_of_orth
-- name    : GlobalTheory.SeqCx.RowLink.dot_corr_of_orth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:28:20.713136+00:00
-- url     : https://prove2.me/theorems/8295c705-1660-5924-8b0f-3c89a228d281
-- title:
--   Row Link: dot corr of orth
-- statement:
--   The Row Link construction uses the dot corr of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsSplitSeqLinkInOrthogonalEqLinkIn.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsSplitSeqLinkInOrthogonalEqLinkIn.lean#L43-L48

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

theorem GlobalTheory.SeqCx.RowLink.dot_corr_of_orth (γ : List ((Fin N → R) × (Fin N → R))) (u v : Fin N → R)
    (hu : ∀ z ∈ γ, u ⬝ᵥ z.1 = 0) : u ⬝ᵥ corr γ v = u ⬝ᵥ v := by sorry
