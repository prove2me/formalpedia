-- Prove2me | Theorems.hex_86.hex_f1.Thm_GlobalTheory_T_divisorsOfConstants_genericFibre_of_closedPoints
-- name    : GlobalTheory.T.divisorsOfConstants_genericFibre_of_closedPoints
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:39:58.661332+00:00
-- url     : https://prove2.me/theorems/86f1ba81-ae81-54c9-b643-6317e6cffbaa
-- title:
--   T: divisors Of Constants generic Fibre of closed Points
-- statement:
--   The T construction uses the divisors Of Constants generic Fibre of closed Points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorsOfConstantsGenericFibreOfClosedPointsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorsOfConstantsGenericFibreOfClosedPointsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsGenericFibreOfClosedPoints
import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_dc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsGenericFibreOfClosedPointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.divisorsOfConstants_genericFibre_of_closedPoints : GlobalTheory.VertUnits.DivConstClosedPts → GlobalTheory.VertUnits.DivConstGeneric := by sorry
