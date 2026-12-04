-- Prove2me | Theorems.hex_6e.hex_c7.Thm_GlobalTheory_PELU_Retype_dOn_inv
-- name    : GlobalTheory.PELU.Retype.dOn_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:45:33.258881+00:00
-- url     : https://prove2.me/theorems/6ec7f350-be77-542a-a395-9f05ac87bfa1
-- title:
--   Retype: d On inv
-- statement:
--   The Retype construction uses the d On inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLatticeFamilyRetypePeriodType.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLatticeFamilyRetypePeriodType.lean#L34-L42

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFamilyConjConstantStatement
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemisimpleRingOfPosFormAdjointClosedStatement
import Definitions.hex_a3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRePosDefAdjointPeriodStatement
import Definitions.hex_70.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLatticeFamilyRetypePeriodType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.PELU GlobalTheory.PELU.Retype
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.PELU.Retype.dOn_inv {n : Type} [Fintype n] [DecidableEq n] (f : E → Matrix n n ℂ) {s : Set E}
    (hf : ∀ i j, DifferentiableOn ℂ (fun b => f b i j) s) (hu : ∀ b ∈ s, (f b).det ≠ 0) (i j : n) :
    DifferentiableOn ℂ (fun b => (f b)⁻¹ i j) s := by sorry
