-- Prove2me | Theorems.hex_86.hex_42.Thm_GlobalTheory_HSAmpGen_good_add
-- name    : GlobalTheory.HSAmpGen.good_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:56:42.719053+00:00
-- url     : https://prove2.me/theorems/8642af8f-63dc-59e8-bad5-3d8868385f63
-- title:
--   HSAmp Gen: good add
-- statement:
--   The HSAmp Gen construction uses the good add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteHomogeneousGeneratorsGradedSubgroup.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteHomogeneousGeneratorsGradedSubgroup.lean#L34-L36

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

theorem GlobalTheory.HSAmpGen.good_add {c : ℕ} {A : ℕ → AddSubgroup K} {p r : Polynomial K} (hp : Good c A p) (hr : Good c A r) :
    Good c A (p + r) := by sorry
