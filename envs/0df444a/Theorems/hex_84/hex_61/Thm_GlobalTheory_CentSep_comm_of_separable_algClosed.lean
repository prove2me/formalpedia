-- Prove2me | Theorems.hex_84.hex_61.Thm_GlobalTheory_CentSep_comm_of_separable_algClosed
-- name    : GlobalTheory.CentSep.comm_of_separable_algClosed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:55.759147+00:00
-- url     : https://prove2.me/theorems/84617721-b1ed-52be-b43b-6b20cdb320ee
-- title:
--   Cent Sep: comm of separable alg Closed
-- statement:
--   The Cent Sep construction uses the comm of separable alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicRealisationHolomorphicMap.lean#L54-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicRealisationHolomorphicMap.lean#L54-L84

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_69.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicRealisationHolomorphicMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
open GlobalTheory GlobalTheory.CentSep

theorem GlobalTheory.CentSep.comm_of_separable_algClosed {L ι : Type} [Field L] [IsAlgClosed L] [Fintype ι] [DecidableEq ι]
    (A G H : Matrix ι ι L) (hs : A.charpoly.Separable) (hG : G * A = A * G) (hH : H * A = A * H) :
    G * H = H * G := by sorry
