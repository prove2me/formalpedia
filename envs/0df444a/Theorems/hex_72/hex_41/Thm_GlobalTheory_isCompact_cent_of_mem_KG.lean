-- Prove2me | Theorems.hex_72.hex_41.Thm_GlobalTheory_isCompact_cent_of_mem_KG
-- name    : GlobalTheory.isCompact_cent_of_mem_KG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:25.281491+00:00
-- url     : https://prove2.me/theorems/72414a54-f86f-5916-a8c3-3e0950eed851
-- title:
--   Global Theory: is Compact cent of mem KG
-- statement:
--   The Global Theory construction uses the is Compact cent of mem KG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactCentOfMemKG.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactCentOfMemKG.lean#L28-L33

import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_af.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactCentOfMemKG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Orb
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.isCompact_cent_of_mem_KG : ∀ (n : ℕ) (ε : Fin n → Bool) (k : UJ ε), k ∈ KG ε → IsRegSS (ujMat ε k) →
    IsCompact (cent k : Set (UJ ε)) := by sorry
