-- Prove2me | Theorems.hex_a7.hex_34.Thm_GlobalTheory_HSAmpGen_good_int_mul
-- name    : GlobalTheory.HSAmpGen.good_int_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:09:18.950939+00:00
-- url     : https://prove2.me/theorems/a7346d24-0d4a-57f3-aed3-de6e0abb0242
-- title:
--   HSAmp Gen: good int mul
-- statement:
--   The HSAmp Gen construction uses the good int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteHomogeneousGeneratorsGradedSubgroup.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteHomogeneousGeneratorsGradedSubgroup.lean#L38-L43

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

theorem GlobalTheory.HSAmpGen.good_int_mul {c : ℕ} {A : ℕ → AddSubgroup K} {p : Polynomial K} (hp : Good c A p) (a : ℤ) :
    Good c A ((a : Polynomial K) * p) := by sorry
