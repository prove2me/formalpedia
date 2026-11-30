-- Prove2me | Theorems.hex_7a.hex_13.Thm_GlobalTheory_SeqCx_map_supported_mem
-- name    : GlobalTheory.SeqCx.map_supported_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:43:06.141129+00:00
-- url     : https://prove2.me/theorems/7a138b8a-9ef9-5860-afad-bf9c017ddcc9
-- title:
--   Seq Cx: map supported mem
-- statement:
--   The Seq Cx construction uses the map supported mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqBoundariesLowerBidegreeOfSubClosed.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqBoundariesLowerBidegreeOfSubClosed.lean#L10-L17

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_15.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqBoundariesLowerBidegreeOfSubClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeqCx
open Finsupp

theorem GlobalTheory.SeqCx.map_supported_mem {α β : Type} {S : Set α}
    (f : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) (P : Submodule ℤ (β →₀ ℤ)) (h : ∀ z ∈ S, f (Finsupp.single z 1) ∈ P) :
    ∀ x ∈ Finsupp.supported ℤ ℤ S, f x ∈ P := by sorry
