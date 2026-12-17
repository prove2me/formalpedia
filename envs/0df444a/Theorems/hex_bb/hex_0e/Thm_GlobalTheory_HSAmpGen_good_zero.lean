-- Prove2me | Theorems.hex_bb.hex_0e.Thm_GlobalTheory_HSAmpGen_good_zero
-- name    : GlobalTheory.HSAmpGen.good_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:17:05.031862+00:00
-- url     : https://prove2.me/theorems/bb0ec8bc-d2f5-5b27-aa91-85644a11016b
-- title:
--   HSAmp Gen: good zero
-- statement:
--   The HSAmp Gen construction uses the good zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteHomogeneousGeneratorsGradedSubgroup.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteHomogeneousGeneratorsGradedSubgroup.lean#L31-L32

import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_1c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteHomogeneousGeneratorsGradedSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSAmpGen
variable {K : Type} [CommRing K] {D : ℕ}

theorem GlobalTheory.HSAmpGen.good_zero (c : ℕ) (A : ℕ → AddSubgroup K) : Good c A 0 := by sorry
