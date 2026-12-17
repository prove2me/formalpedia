-- Prove2me | Theorems.hex_86.hex_b0.Thm_GlobalTheory_LineForm_TopInt_part_smul_nonpos
-- name    : GlobalTheory.LineForm.TopInt.part_smul_nonpos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:22:27.726478+00:00
-- url     : https://prove2.me/theorems/86b0039d-1030-5b46-828c-647204f29469
-- title:
--   Top Int: part smul nonpos
-- statement:
--   The Top Int construction uses the part smul nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasTopFormIntegralFiniteAdditiveHomogeneous.lean#L167-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasTopFormIntegralFiniteAdditiveHomogeneous.lean#L167-L172

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Definitions.hex_b9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMeasUnivNeTopOfCompactStatement
import Definitions.hex_77.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneous
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ENNReal
open GlobalTheory.CxForm GlobalTheory.ChartGlue
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.TopInt
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
variable [MeasurableSpace M]
variable [BorelSpace M] [SecondCountableTopology M]

theorem GlobalTheory.LineForm.TopInt.part_smul_nonpos {α : A.Fld} (hα : A.IsForm α) {t : ℝ} (ht : t ≤ 0) (ε : ℤˣ) :
    A.part ((t : ℂ) • α) ε = ENNReal.ofReal (-t) • A.part α (-ε) := by sorry
