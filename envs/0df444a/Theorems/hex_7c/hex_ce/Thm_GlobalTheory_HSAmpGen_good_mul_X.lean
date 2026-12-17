-- Prove2me | Theorems.hex_7c.hex_ce.Thm_GlobalTheory_HSAmpGen_good_mul_X
-- name    : GlobalTheory.HSAmpGen.good_mul_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:09:25.847826+00:00
-- url     : https://prove2.me/theorems/7cce2cae-3658-5a3d-8954-65dac1a93428
-- title:
--   HSAmp Gen: good mul X
-- statement:
--   The HSAmp Gen construction uses the good mul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteHomogeneousGeneratorsGradedSubgroup.lean#L45-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteHomogeneousGeneratorsGradedSubgroup.lean#L45-L59

import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_1c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteHomogeneousGeneratorsGradedSubgroup
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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

theorem GlobalTheory.HSAmpGen.good_mul_X {c : ℕ} {A : ℕ → AddSubgroup K} {p : Polynomial K} (hp : Good c A p) (a : K)
    (hA : ∀ q, ∀ f ∈ A q, a * f ∈ A (q + 1)) :
    Good c A (Polynomial.C a * Polynomial.X * p) := by sorry
