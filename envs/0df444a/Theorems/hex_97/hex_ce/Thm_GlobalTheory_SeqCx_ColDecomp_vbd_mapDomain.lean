-- Prove2me | Theorems.hex_97.hex_ce.Thm_GlobalTheory_SeqCx_ColDecomp_vbd_mapDomain
-- name    : GlobalTheory.SeqCx.ColDecomp.vbd_mapDomain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:40:19.225767+00:00
-- url     : https://prove2.me/theorems/97ce0643-a4bf-5946-a6d5-0017eabe4cac
-- title:
--   Col Decomp: vbd map Domain
-- statement:
--   The Col Decomp construction uses the vbd map Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqVerticalCycleIsBoundaryOfSlicesExact.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqVerticalCycleIsBoundaryOfSlicesExact.lean#L32-L41

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_1b.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqVerticalCycleIsBoundaryOfSlicesExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.ColDecomp

theorem GlobalTheory.SeqCx.ColDecomp.vbd_mapDomain {V W : Type} (l : List V) (c : List W →₀ ℤ) :
    vbd V W (Finsupp.mapDomain (fun w => (l, w)) c) = Finsupp.mapDomain (fun w => (l, w)) (bd W c) := by sorry
