-- Prove2me | Theorems.hex_c4.hex_69.Thm_GlobalTheory_SeqCx_DblRow_proj_apply
-- name    : GlobalTheory.SeqCx.DblRow.proj_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:39:30.759132+00:00
-- url     : https://prove2.me/theorems/c469d60d-a99f-4624-bbd0-3437418b4d0e
-- title:
--   Dbl Row: proj apply
-- statement:
--   The Dbl Row construction uses the proj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqHorizontalCycleIsBoundaryOfSlicesExact.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqHorizontalCycleIsBoundaryOfSlicesExact.lean#L20-L21

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_aa.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqHorizontalCycleIsBoundaryOfSlicesExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open GlobalTheory GlobalTheory.SeqCx
open GlobalTheory.SeqCx.DblRow
variable {V W : Type}

theorem GlobalTheory.SeqCx.DblRow.proj_apply (w : List W) (x : List V × List W →₀ ℤ) (l : List V) :
    proj w x l = x (l, w) := by sorry
