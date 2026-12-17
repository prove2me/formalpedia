-- Prove2me | Theorems.hex_87.hex_e4.Thm_GlobalTheory_LineForm_TopInt_part_congr
-- name    : GlobalTheory.LineForm.TopInt.part_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:40:20.876301+00:00
-- url     : https://prove2.me/theorems/87e487b9-55e3-5880-bf60-fbace5459ebf
-- title:
--   Top Int: part congr
-- statement:
--   The Top Int construction uses the part congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasTopFormIntegralFiniteAdditiveHomogeneous.lean#L174-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasTopFormIntegralFiniteAdditiveHomogeneous.lean#L174-L182

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Definitions.hex_b9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMeasUnivNeTopOfCompactStatement
import Definitions.hex_77.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneous
import Theorems.hex_3b.hex_4e.Thm_GlobalTheory_CurveDens_part_congr
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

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

theorem GlobalTheory.LineForm.TopInt.part_congr {α β : A.Fld} (h : ∀ x, dens (α x) = dens (β x)) (ε : ℤˣ) : A.part α ε = A.part β ε := by sorry
